#!/usr/bin/env python3
"""Collect recent public bibliographic metadata from arXiv, OpenAlex and Crossref."""

import argparse
from datetime import date, datetime, timedelta, timezone
import json
import os
from pathlib import Path
import re
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
ATOM = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}
CONTACT = os.environ.get("LITERATURE_CONTACT", "")


def fetch(url, params, headers=None):
    user_agent = "AstraMathematicalUniversality/0.1 (public scholarly metadata monitor)"
    if CONTACT:
        user_agent += f" mailto:{CONTACT}"
    req = Request(url + "?" + urlencode(params), headers={"User-Agent": user_agent, **(headers or {})})
    for attempt in range(3):
        try:
            with urlopen(req, timeout=30) as response:
                return response.read()
        except HTTPError as exc:
            if exc.code not in {429, 500, 502, 503, 504} or attempt == 2:
                raise
            retry = exc.headers.get("Retry-After", "")
            time.sleep(min(int(retry), 60) if retry.isdigit() else 5 * (attempt + 1))
        except (URLError, TimeoutError):
            if attempt == 2:
                raise
            time.sleep(5 * (attempt + 1))


def record(title, authors, published, url, doi=None, arxiv_id=None):
    if not title or not url:
        return None
    if doi:
        doi = re.sub(r"^https?://(?:dx\.)?doi\.org/", "", doi.strip(), flags=re.I).lower()
    return {"title": " ".join(title.split()), "authors": authors, "published": published,
            "url": url, "doi": doi, "arxiv_id": arxiv_id}


def arxiv(query, since, limit):
    start = since.strftime("%Y%m%d0000")
    end = datetime.now(timezone.utc).strftime("%Y%m%d2359")
    payload = fetch("https://export.arxiv.org/api/query", {
        "search_query": f"({query['arxiv_query']}) AND submittedDate:[{start} TO {end}]",
        "start": 0, "max_results": limit, "sortBy": "submittedDate", "sortOrder": "descending",
    })
    results = []
    for entry in ET.fromstring(payload).findall("a:entry", ATOM):
        url = entry.findtext("a:id", namespaces=ATOM) or ""
        identifier = re.sub(r"v\d+$", "", url.split("/abs/")[-1])
        results.append(record(entry.findtext("a:title", namespaces=ATOM),
                              [a.findtext("a:name", namespaces=ATOM) for a in entry.findall("a:author", ATOM)],
                              (entry.findtext("a:published", namespaces=ATOM) or "")[:10],
                              url.replace("http://", "https://", 1),
                              entry.findtext("arxiv:doi", namespaces=ATOM), identifier))
    return results


def openalex(query, since, limit):
    headers = {}
    if key := os.environ.get("OPENALEX_API_KEY"):
        headers["Authorization"] = f"Bearer {key}"
    payload = json.loads(fetch("https://api.openalex.org/works", {
        "search": query["query"], "filter": f"from_publication_date:{since.isoformat()}",
        "per_page": limit, "sort": "relevance_score:desc",
        "select": "id,doi,title,publication_date,authorships",
    }, headers))
    return [record(item["title"], [a["author"]["display_name"] for a in item["authorships"]],
                   item["publication_date"], item.get("doi") or item["id"], item.get("doi"))
            for item in payload["results"]]


def crossref(query, since, limit):
    params = {"query.bibliographic": query["query"], "filter": f"from-pub-date:{since.isoformat()}",
              "rows": limit, "select": "DOI,title,author,published,URL", "sort": "relevance"}
    if CONTACT:
        params["mailto"] = CONTACT
    payload = json.loads(fetch("https://api.crossref.org/works", params))
    results = []
    for item in payload["message"]["items"]:
        parts = item.get("published", {}).get("date-parts", [[]])[0]
        published = "-".join([str(parts[0]), *(f"{n:02d}" for n in parts[1:])]) if parts else ""
        authors = [" ".join(filter(None, (a.get("given"), a.get("family"), a.get("name"))))
                   for a in item.get("author", [])]
        results.append(record((item.get("title") or [""])[0], authors, published,
                              item.get("URL") or f"https://doi.org/{item['DOI']}", item.get("DOI")))
    return results


def keys(item):
    values = {"title:" + re.sub(r"\W+", "", item["title"].casefold())}
    if item["doi"]:
        values.add("doi:" + item["doi"])
    if item["arxiv_id"]:
        values.add("arxiv:" + item["arxiv_id"])
    return values


def merge(results, item, source, label):
    if item is None:
        return
    matches = [existing for existing in results if keys(existing) & keys(item)]
    item.update(sources=[source], queries=[label])
    for existing in matches:
        for field in ("doi", "arxiv_id", "published", "authors"):
            if not item[field]:
                item[field] = existing[field]
        item["sources"] = sorted(set(item["sources"] + existing["sources"]))
        item["queries"] = sorted(set(item["queries"] + existing["queries"]))
        results.remove(existing)
    results.append(item)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--days", type=int, help="Override lookback period")
    parser.add_argument("--config", type=Path, default=ROOT / "research/literature.json",
                        help="Search configuration for a particular project")
    args = parser.parse_args()
    config = json.loads(args.config.read_text())
    days = args.days if args.days is not None else config["lookback_days"]
    limit = config["results_per_query"]
    if not 1 <= days <= 3650 or not 1 <= limit <= 100 or not config["queries"]:
        raise ValueError("Invalid monitoring query configuration")
    since = datetime.now(timezone.utc).date() - timedelta(days=days)
    results, coverage = [], []
    sources = {"arXiv": arxiv, "OpenAlex": openalex, "Crossref": crossref}
    for query in config["queries"]:
        for source, search in sources.items():
            status = {"source": source, "query": query["label"]}
            try:
                records = search(query, since, limit)
                for item in records:
                    merge(results, item, source, query["label"])
                status.update(status="ok", returned=len(records))
            except (HTTPError, URLError, TimeoutError, ValueError, KeyError, ET.ParseError) as exc:
                # Avoid including request URLs or API keys in logs.
                status.update(status="failed", error=f"HTTP {exc.code}" if isinstance(exc, HTTPError) else type(exc).__name__)
            coverage.append(status)
            if source == "arXiv":
                time.sleep(3)
    results.sort(key=lambda item: (item["published"] or "", item["title"]), reverse=True)
    output = ROOT / ".research-build"
    output.mkdir(exist_ok=True)
    report = {"searched_at": datetime.now(timezone.utc).isoformat(), "since": str(since),
              "coverage": coverage, "results": results}
    (output / "literature.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    lines = ["# Literature monitor", "", f"Publication lookback begins {since}.", "",
             "Search coverage:", ""]
    for status in coverage:
        detail = f"{status['returned']} records" if status["status"] == "ok" else status["error"]
        lines.append(f"- {status['source']} / {status['query']}: {status['status']} ({detail})")
    lines += ["", "## Candidate papers", "", "Relevance and claims require human review.", ""]
    for item in results:
        title = item["title"].replace("[", "\\[").replace("]", "\\]")
        lines.extend([f"- [{title}]({item['url']}) ({item['published'] or 'date unknown'})",
                      f"  — {', '.join(item['authors'])}; {', '.join(item['sources'])}"])
    (output / "literature.md").write_text("\n".join(lines) + "\n")
    print(f"Collected {len(results)} distinct candidate works; {sum(s['status'] == 'failed' for s in coverage)} failed searches")
    if any(s["status"] != "ok" for s in coverage):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
