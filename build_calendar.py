#!/usr/bin/env python3
"""
Turn the Goethe-Institut USA event RSS feeds into iCalendar (.ics) files that
Apple Calendar, Google Calendar or Outlook can subscribe to.

Writes one calendar per city (docs/goethe-<city>.ics) plus a combined
calendar of all cities (docs/goethe-usa.ics).

- Event dates come from the feed (title, sort_key, or pubDate), including
  date ranges such as "04.01.2027-11.03.2027".
- Start/end time, time zone and venue are read from each event's page.
  If a page can't be read, the event becomes an all-day event.
- Events are kept in events.json, so past events stay in the calendar after
  they drop out of the 10-item feeds.

Standard library only; no pip install needed.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import time
import urllib.request
import xml.etree.ElementTree as ET
from datetime import date, datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from html.parser import HTMLParser
from pathlib import Path
from zoneinfo import ZoneInfo

# ---------------------------------------------------------------- settings

# Source: https://www.goethe.de/ins/us/en/rss.html
# Remove a city here if you don't want it in any calendar.
CITIES = [
    # code   short  name             time zone              output file
    ("bos", "BOS", "Boston",        "America/New_York",    "goethe-boston.ics"),
    ("chi", "CHI", "Chicago",       "America/Chicago",     "goethe-chicago.ics"),
    ("los", "LA",  "Los Angeles",   "America/Los_Angeles", "goethe-la.ics"),
    ("ney", "NY",  "New York",      "America/New_York",    "goethe-ny.ics"),
    ("saf", "SF",  "San Francisco", "America/Los_Angeles", "goethe-sf.ics"),
    ("was", "DC",  "Washington",    "America/New_York",    "goethe-dc.ics"),
]
FEED_URL = "https://www.goethe.de/ins/us/en/rss/{code}/ver.rss"
COMBINED_FILE = "goethe-usa.ics"
COMBINED_NAME = "Goethe-Institut USA"

DEFAULT_DURATION = timedelta(hours=2)  # when a page shows a start time only
# Events longer than this many days (exhibitions, streaming series) appear as
# a single all-day entry on their opening day, with the end date in the title,
# instead of a bar across every day. Set to 0 to always show the full span.
LONG_EVENT_DAYS = 14
KEEP_DAYS = 400                         # drop archived events older than this
USER_AGENT = "Mozilla/5.0 (personal calendar feed; +https://github.com)"

TZ_ABBR = {
    "PT": "America/Los_Angeles", "PST": "America/Los_Angeles", "PDT": "America/Los_Angeles",
    "MT": "America/Denver", "MST": "America/Denver", "MDT": "America/Denver",
    "CT": "America/Chicago", "CST": "America/Chicago", "CDT": "America/Chicago",
    "ET": "America/New_York", "EST": "America/New_York", "EDT": "America/New_York",
}
CONTENT_NS = "{http://purl.org/rss/1.0/modules/content/}encoded"
CITY = {c[0]: dict(code=c[0], short=c[1], name=c[2], tz=c[3], file=c[4]) for c in CITIES}


# ---------------------------------------------------------------- fetching

def fetch(url: str, retries: int = 3) -> str:
    last = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=30) as resp:
                charset = resp.headers.get_content_charset() or "utf-8"
                return resp.read().decode(charset, errors="replace")
        except Exception as exc:  # noqa: BLE001
            last = exc
            time.sleep(2 * (attempt + 1))
    raise RuntimeError(f"could not fetch {url}: {last}")


# ---------------------------------------------------------------- html -> text

class _TextExtractor(HTMLParser):
    BLOCK = {"p", "div", "br", "li", "ul", "ol", "h1", "h2", "h3", "h4", "h5", "h6",
             "tr", "td", "th", "section", "article", "header", "footer", "dd", "dt",
             "address"}
    SKIP = {"script", "style", "noscript", "svg", "head"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts: list[str] = []
        self._skip = 0

    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP:
            self._skip += 1
        elif tag in self.BLOCK:
            self.parts.append("\n")

    def handle_endtag(self, tag):
        if tag in self.SKIP:
            self._skip = max(0, self._skip - 1)
        elif tag in self.BLOCK:
            self.parts.append("\n")

    def handle_data(self, data):
        if not self._skip:
            self.parts.append(data)


def html_to_lines(markup: str) -> list[str]:
    p = _TextExtractor()
    p.feed(markup or "")
    text = "".join(p.parts).replace("\xa0", " ")
    lines = [re.sub(r"[ \t\r\f\v]+", " ", ln).strip() for ln in text.split("\n")]
    return [ln for ln in lines if ln]


def html_to_text(markup: str) -> str:
    return "\n".join(html_to_lines(markup))


# ---------------------------------------------------------------- parsing

TIME_RE = re.compile(
    r"(?P<start>\d{1,2}(?::\d{2})?\s*[AaPp]\.?\s?[Mm]\.?)"
    r"(?:\s*(?:-|–|—|to)\s*(?P<end>\d{1,2}(?::\d{2})?\s*[AaPp]\.?\s?[Mm]\.?))?"
    r"(?:\s*,?\s*(?P<tz>[PMCE][SD]?T)\b)?"
)
PAGE_DATE_RE = re.compile(r"\b(\d{2})/(\d{2})/(\d{4})\b")
TITLE_RE = re.compile(
    r"\s*(?P<kind>[^:]+?)\s*:\s*"
    r"(?P<d1>\d{2}\.\d{2}\.\d{4})(?:\s*[-–]\s*(?P<d2>\d{2}\.\d{2}\.\d{4}))?"
    r"\s*,\s*(?P<name>.+)", re.S)
LOCATION_SKIP = re.compile(
    r"^(price|language|in \w+|free|registration|rsvp|tickets?|save to calendar|"
    r"share|back|more|details?)\b", re.I)
LOOKS_LIKE_PLACE = re.compile(r",\s*[A-Z]{2}\b|\bonline\b|goethe-institut", re.I)


def dmy(s: str) -> date:
    d, m, y = s.split(".")
    return date(int(y), int(m), int(d))


def parse_clock(s: str) -> tuple[int, int]:
    s = s.upper().replace(".", "").replace(" ", "")
    m = re.match(r"(\d{1,2})(?::(\d{2}))?(AM|PM)", s)
    if not m:
        raise ValueError(s)
    h, mi, ap = int(m.group(1)), int(m.group(2) or 0), m.group(3)
    if h == 12:
        h = 0
    if ap == "PM":
        h += 12
    return h, mi


def parse_title(raw: str) -> dict:
    """'Exhibition : 04.01.2027-11.03.2027, Inner Lining' -> parts."""
    m = TITLE_RE.match(raw)
    if not m:
        return {"title": raw.strip()}
    out = {"title": f"{m.group('name').strip()} ({m.group('kind').strip()})",
           "date": dmy(m.group("d1"))}
    if m.group("d2"):
        out["end_date"] = dmy(m.group("d2"))
    return out


def parse_detail_page(markup: str, ev_date: date, want_time: bool = True) -> dict:
    """Pull start/end time, time zone and venue out of an event page."""
    lines = html_to_lines(markup)
    out: dict = {}

    # Only look at the part of the page that belongs to this event: start at
    # the first line showing this event's date (MM/DD/YYYY), if present.
    target = ev_date.strftime("%m/%d/%Y")
    start_idx = next((i for i, ln in enumerate(lines) if target in ln), 0)
    window = lines[start_idx:start_idx + 25]

    def venue_after(cands, strict=False):
        for cand in cands:
            if LOCATION_SKIP.match(cand) or PAGE_DATE_RE.search(cand) or TIME_RE.search(cand):
                continue
            if 3 <= len(cand) <= 160 and (not strict or LOOKS_LIKE_PLACE.search(cand)):
                return cand
            if not strict:
                return None
        return None

    for i, ln in enumerate(window):
        m = TIME_RE.search(ln)
        if not m:
            continue
        try:
            sh, sm = parse_clock(m.group("start"))
            eh_em = parse_clock(m.group("end")) if m.group("end") else None
        except ValueError:
            continue
        if want_time:
            out["start"] = f"{sh:02d}:{sm:02d}"
            if eh_em:
                out["end"] = f"{eh_em[0]:02d}:{eh_em[1]:02d}"
            if m.group("tz"):
                out["tz"] = TZ_ABBR.get(m.group("tz").upper())
        # Venue: text after the time on the same line, else the next line
        # that isn't a label / price / date.
        rest = ln[m.end():].strip(" ,|–-")
        if 3 <= len(rest) <= 160 and not LOCATION_SKIP.match(rest):
            out["location"] = rest
        else:
            loc = venue_after(window[i + 1:i + 5])
            if loc:
                out["location"] = loc
        return {k: v for k, v in out.items() if v}

    # No time on the page (typical for exhibitions): look for a venue line.
    loc = venue_after(window[1:8], strict=True)
    if loc:
        out["location"] = loc
    return out


def parse_feed(xml_text: str, city: str) -> list[dict]:
    root = ET.fromstring(xml_text.encode("utf-8"))
    items = []
    for it in root.iter("item"):
        def t(tag):
            el = it.find(tag)
            return (el.text or "").strip() if el is not None and el.text else ""
        guid = t("guid") or t("object_id") or t("link")
        raw_title = t("title")
        parts = parse_title(raw_title)
        d = parts.get("date")
        if d is None:
            sk = t("sort_key")
            if re.fullmatch(r"\d{8}\d*", sk):
                d = date(int(sk[:4]), int(sk[4:6]), int(sk[6:8]))
            elif t("pubDate"):
                try:
                    d = parsedate_to_datetime(t("pubDate")).date()
                except Exception:  # noqa: BLE001
                    d = None
        if d is None:
            print(f"  ! skipping item without a date: {raw_title!r}", file=sys.stderr)
            continue
        rec = {
            "guid": guid,
            "city": city,
            "title": parts["title"],
            "link": t("link"),
            "category": t("category"),
            "description": html_to_text(t(CONTENT_NS) or t("description")),
            "date": d.isoformat(),
        }
        if parts.get("end_date") and parts["end_date"] > d:
            rec["end_date"] = parts["end_date"].isoformat()
        items.append(rec)
    return items


# ---------------------------------------------------------------- ics output

def ics_escape(s: str) -> str:
    return (s.replace("\\", "\\\\").replace(";", r"\;").replace(",", r"\,")
             .replace("\r\n", r"\n").replace("\n", r"\n"))


def fold(line: str) -> str:
    """Fold to 75 octets per RFC 5545 without splitting UTF-8 characters."""
    out, cur, size = [], "", 0
    for ch in line:
        b = len(ch.encode("utf-8"))
        if size + b > 75:
            out.append(cur)
            cur, size = " " + ch, 1 + b
        else:
            cur += ch
            size += b
    out.append(cur)
    return "\r\n".join(out)


def utc_stamp(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def vevent(ev: dict, now: datetime, prefix: str = "") -> list[str]:
    city = CITY.get(ev["city"], {})
    d = date.fromisoformat(ev["date"])
    end_d = date.fromisoformat(ev["end_date"]) if ev.get("end_date") else None
    title = ev["title"]
    lines = ["BEGIN:VEVENT",
             f"UID:goethe-{ev['guid']}@goethe-us-calendar",
             f"DTSTAMP:{ev.get('first_seen') or utc_stamp(now)}"]

    if end_d:                                   # multi-day event
        span = (end_d - d).days + 1
        if LONG_EVENT_DAYS and span > LONG_EVENT_DAYS:
            title += f", through {end_d.strftime('%b')} {end_d.day}, {end_d.year}"
            last = d
        else:
            last = end_d
        lines += [f"DTSTART;VALUE=DATE:{d.strftime('%Y%m%d')}",
                  f"DTEND;VALUE=DATE:{(last + timedelta(days=1)).strftime('%Y%m%d')}",
                  "TRANSP:TRANSPARENT"]
    elif ev.get("start"):
        tz = ZoneInfo(ev.get("tz") or city.get("tz", "UTC"))
        sh, sm = map(int, ev["start"].split(":"))
        start = datetime(d.year, d.month, d.day, sh, sm, tzinfo=tz)
        if ev.get("end"):
            eh, em = map(int, ev["end"].split(":"))
            end = datetime(d.year, d.month, d.day, eh, em, tzinfo=tz)
            if end <= start:                    # runs past midnight
                end += timedelta(days=1)
        else:
            end = start + DEFAULT_DURATION
        lines += [f"DTSTART:{utc_stamp(start)}", f"DTEND:{utc_stamp(end)}"]
    else:                                       # time unknown
        lines += [f"DTSTART;VALUE=DATE:{d.strftime('%Y%m%d')}",
                  f"DTEND;VALUE=DATE:{(d + timedelta(days=1)).strftime('%Y%m%d')}",
                  "TRANSP:TRANSPARENT"]

    lines.append(f"SUMMARY:{ics_escape(prefix + title)}")
    default_loc = f"Goethe-Institut {city.get('name', '')}".strip()
    lines.append(f"LOCATION:{ics_escape(ev.get('location') or default_loc)}")
    desc = ev.get("description", "")
    if len(desc) > 1500:
        desc = desc[:1500].rsplit(" ", 1)[0] + " …"
    if ev.get("link"):
        desc = f"{desc}\n\n{ev['link']}".strip()
        lines.append(f"URL:{ev['link']}")
    if ev.get("category"):
        lines.append(f"CATEGORIES:{ics_escape(ev['category'])}")
    lines.append(f"DESCRIPTION:{ics_escape(desc)}")
    lines.append("END:VEVENT")
    return lines


def build_ics(name: str, tz: str, events: list[dict], now: datetime, prefix_city: bool) -> str:
    lines = [
        "BEGIN:VCALENDAR",
        "VERSION:2.0",
        "PRODID:-//goethe-us-calendar//EN",
        "CALSCALE:GREGORIAN",
        "METHOD:PUBLISH",
        f"X-WR-CALNAME:{ics_escape(name)}",
        f"X-WR-TIMEZONE:{tz}",
        "REFRESH-INTERVAL;VALUE=DURATION:PT12H",
        "X-PUBLISHED-TTL:PT12H",
    ]
    for ev in sorted(events, key=lambda e: (e["date"], e.get("start", ""), e["guid"])):
        prefix = f"{CITY[ev['city']]['short']} · " if prefix_city and ev["city"] in CITY else ""
        lines += vevent(ev, now, prefix)
    lines.append("END:VCALENDAR")
    return "\r\n".join(fold(ln) for ln in lines) + "\r\n"


# ---------------------------------------------------------------- main

def load_cache(path: Path) -> dict:
    if not path.exists():
        return {}
    data = json.loads(path.read_text("utf-8"))
    out = {}
    for key, ev in data.items():
        # Migrate the earlier San Francisco-only format (keyed by guid, no city).
        ev.setdefault("city", "saf")
        ev.pop("title_raw", None); ev.pop("sort_key", None); ev.pop("pubDate", None)
        out[f"{ev['city']}/{ev['guid']}"] = ev
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--cache", default="events.json")
    ap.add_argument("--out-dir", default="docs")
    ap.add_argument("--feeds-dir", help="read feeds from <dir>/<city>.rss instead of the web (testing)")
    ap.add_argument("--pages-dir", help="read event pages from <dir>/<guid>.html instead of the web (testing)")
    ap.add_argument("--no-details", action="store_true", help="don't fetch event pages")
    args = ap.parse_args()

    now = datetime.now(timezone.utc)
    today = now.date()
    cache_path, out_dir = Path(args.cache), Path(args.out_dir)
    cache = load_cache(cache_path)
    failed = []

    for code, city in CITY.items():
        print(f"{city['name']}:")
        try:
            if args.feeds_dir:
                feed_text = (Path(args.feeds_dir) / f"{code}.rss").read_text("utf-8")
            else:
                feed_text = fetch(FEED_URL.format(code=code))
            items = parse_feed(feed_text, code)
        except Exception as exc:  # noqa: BLE001 - keep this city's cached events
            print(f"  ! feed unavailable, keeping saved events: {exc}", file=sys.stderr)
            failed.append(city["name"])
            continue

        for item in items:
            key = f"{code}/{item['guid']}"
            old = cache.get(key, {})
            ev = {**old, **item}
            if "end_date" not in item:
                ev.pop("end_date", None)
            ev.setdefault("first_seen", utc_stamp(now))
            last_day = date.fromisoformat(ev.get("end_date") or ev["date"])
            # Re-read pages for upcoming events (details can change);
            # past events keep what was read before.
            need = (not args.no_details and item.get("link")
                    and (last_day >= today - timedelta(days=1) or not old.get("checked")))
            if need:
                try:
                    if args.pages_dir:
                        page = (Path(args.pages_dir) / f"{item['guid']}.html").read_text("utf-8")
                    else:
                        page = fetch(item["link"])
                        time.sleep(1)  # be polite
                    details = parse_detail_page(page, date.fromisoformat(item["date"]),
                                                want_time="end_date" not in item)
                    for k in ("start", "end", "tz", "location"):
                        ev.pop(k, None)
                    ev.update(details)
                    ev["checked"] = True
                except Exception as exc:  # noqa: BLE001 - keep any cached details
                    print(f"  ! details unavailable for {item['title']!r}: {exc}", file=sys.stderr)
            when = ("until " + ev["end_date"]) if ev.get("end_date") else ev.get("start", "all-day")
            print(f"  {ev['date']} {when:>17}  {ev['title']}  @ {ev.get('location', '-')}")
            cache[key] = ev

    cutoff = (today - timedelta(days=KEEP_DAYS)).isoformat()
    cache = {k: v for k, v in cache.items()
             if (v.get("end_date") or v["date"]) >= cutoff and v["city"] in CITY}

    out_dir.mkdir(parents=True, exist_ok=True)
    for code, city in CITY.items():
        evs = [e for e in cache.values() if e["city"] == code]
        ics = build_ics(f"Goethe-Institut {city['name']}", city["tz"], evs, now, prefix_city=False)
        (out_dir / city["file"]).write_bytes(ics.encode("utf-8"))
    ics = build_ics(COMBINED_NAME, "America/New_York", list(cache.values()), now, prefix_city=True)
    (out_dir / COMBINED_FILE).write_bytes(ics.encode("utf-8"))

    cache_path.write_text(json.dumps(cache, indent=2, ensure_ascii=False, sort_keys=True) + "\n", "utf-8")
    print(f"\nWrote {len(CITY) + 1} calendars to {out_dir}/ ({len(cache)} events)")
    if failed:
        print(f"Feeds unavailable this run: {', '.join(failed)}", file=sys.stderr)
    # Fail the run (so GitHub emails you) only if every feed failed.
    return 1 if len(failed) == len(CITY) else 0


if __name__ == "__main__":
    sys.exit(main())
