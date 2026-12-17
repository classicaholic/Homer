#!/usr/bin/env python3
"""
Homer's Epics index.html & search_index.js 생성기 (v3)
- xml_to_html.py가 생성한 iliad_01.html~iliad_24.html, odyssey_01.html~odyssey_24.html 스캔
- 좌우 2단(Iliad | Odyssey), 각 박스 내부 3열 8행(1–8 | 9–16 | 17–24) + 중앙 세로 구분선
- 카드 표기: Book 1~24 + 그리스어 Ἰλιάδος Α–Ω(Iliad) / Ὀδυσσείας α–ω(Odyssey)
- 상단 Credit 1줄 축약 및 그리스어·영어 통합 search_index.js 생성
- 표준 라이브러리만 사용
"""

import argparse
import html
import json
import re
from html.parser import HTMLParser
from pathlib import Path

# ----------------------------------------------------------------------
# 사이트 메타데이터 & Perseus 출처 설정
# ----------------------------------------------------------------------
SITE_TITLE = "Homer’s Epics"
SITE_SUBTITLE_PREFIX = "TLG 0012 · Ὁμήρου Ἔπη"
EDITION_SINCE = "2026"
PERSEUS_SITE_URL = "https://www.perseus.tufts.edu/"
PERSEUS_REPO_BASE = "https://github.com/PerseusDL/canonical-greekLit"
PERSEUS_COMMIT_SHA = "8eaad8b8140c96ff6dbbb3aa750af81b88e46807"
PERSEUS_FOLDER_PERMALINK = f"{PERSEUS_REPO_BASE}/tree/{PERSEUS_COMMIT_SHA}/data/tlg0012"
DEPLOY_URL = "https://classicaholic.synology.me/Homer/"
THIS_REPO_URL = "https://github.com/classicaholic/Homer/"

# 전통 24권 그리스 문자 (일리아스 대문자 Α–Ω, 오디세이아 소문자 α–ω)
GREEK_BOOK_LETTERS: list[tuple[str, str, str]] = [
    ("Alpha", "Α", "α"),
    ("Beta", "Β", "β"),
    ("Gamma", "Γ", "γ"),
    ("Delta", "Δ", "δ"),
    ("Epsilon", "Ε", "ε"),
    ("Zeta", "Ζ", "ζ"),
    ("Eta", "Η", "η"),
    ("Theta", "Θ", "θ"),
    ("Iota", "Ι", "ι"),
    ("Kappa", "Κ", "κ"),
    ("Lambda", "Λ", "λ"),
    ("Mu", "Μ", "μ"),
    ("Nu", "Ν", "ν"),
    ("Xi", "Ξ", "ξ"),
    ("Omicron", "Ο", "ο"),
    ("Pi", "Π", "π"),
    ("Rho", "Ρ", "ρ"),
    ("Sigma", "Σ", "σ"),
    ("Tau", "Τ", "τ"),
    ("Upsilon", "Υ", "υ"),
    ("Phi", "Φ", "φ"),
    ("Chi", "Χ", "χ"),
    ("Psi", "Ψ", "ψ"),
    ("Omega", "Ω", "ω"),
]

WORKS_SPEC = [
    {
        "work_id": "tlg001",
        "slug": "iliad",
        "en_title": "Iliad",
        "grc_title": "Ἰλιάς",
        "ko_title": "일리아스",
        "files": [
            ("Greek Original (D. B. Monro & T. W. Allen, Clarendon Press, 1908–1920)", "tlg0012.tlg001.perseus-grc2.xml"),
            ("English Translation (A. T. Murray, Loeb Classical Library, 1924–1925)", "tlg0012.tlg001.perseus-eng3.xml"),
            ("English Translation (Samuel Butler, Longmans, Green, and Co., 1898)", "tlg0012.tlg001.perseus-eng4.xml"),
        ],
    },
    {
        "work_id": "tlg002",
        "slug": "odyssey",
        "en_title": "Odyssey",
        "grc_title": "Ὀδύσσεια",
        "ko_title": "오디세이아",
        "files": [
            ("Greek Original (A. T. Murray, Loeb Classical Library, 1919)", "tlg0012.tlg002.perseus-grc2.xml"),
            ("English Translation (A. T. Murray, Loeb Classical Library, 1919)", "tlg0012.tlg002.perseus-eng3.xml"),
            ("English Translation (Samuel Butler, A. C. Fifield, 1900)", "tlg0012.tlg002.perseus-eng4.xml"),
        ],
    },
]


def esc(text: str) -> str:
    return html.escape(text or "", quote=True)


def clean_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text or "").strip()


def book_greek_label(slug: str, book_num: int) -> tuple[str, str]:
    """(영문 알파벳명, 그리스어 Ἰλιάδος Α / Ὀδυσσείας α 표기) 반환."""
    idx = book_num - 1
    prefix = "Ἰλιάδος" if slug == "iliad" else "Ὀδυσσείας"
    if 0 <= idx < len(GREEK_BOOK_LETTERS):
        en_name, upper_ch, lower_ch = GREEK_BOOK_LETTERS[idx]
        letter = upper_ch if slug == "iliad" else lower_ch
        return en_name, f"{prefix} {letter}"
    return f"Book {book_num}", f"{prefix} {book_num}"


class BookSearchExtractor(HTMLParser):
    """권별 HTML에서 card 단위의 (start_line, end_line, grc, eng3, eng4, card_n)과 총 행 수 추출."""

    VOID_TAGS = {"br", "hr", "img", "meta", "link", "input", "wbr"}
    SKIP_CLASSES = {
        "line-no",
        "eng-line-no",
        "card-badge",
        "col-inline-label",
        "tei-del",
        "tei-note-ref",
        "eng-note",
        "crit-br",
    }

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.cards: list[list[object]] = []
        self.total_lines: int = 0
        self._stack: list[tuple[str, str]] = []
        self._skip_depth: int = 0
        self._cur_card: dict[str, object] | None = None
        self._cur_col: str = ""

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag in self.VOID_TAGS:
            return
        amap = dict(attrs)
        cls_tokens = set((amap.get("class") or "").split())

        if tag == "section" and "card-block" in cls_tokens:
            self._cur_card = {
                "card_n": (amap.get("data-card") or "1").strip(),
                "start": int(amap.get("data-start") or "1"),
                "end": int(amap.get("data-end") or "1"),
                "grc": [],
                "eng3": [],
                "eng4": [],
            }
            self._stack.append((tag, "card"))
            return

        if self._cur_card is not None:
            if tag == "div" and "card-col-grc" in cls_tokens:
                self._cur_col = "grc"
                self._stack.append((tag, "col"))
                return
            if tag == "div" and "card-col-eng3" in cls_tokens:
                self._cur_col = "eng3"
                self._stack.append((tag, "col"))
                return
            if tag == "div" and "card-col-eng4" in cls_tokens:
                self._cur_col = "eng4"
                self._stack.append((tag, "col"))
                return

            if "verse-row" in cls_tokens and self._cur_col == "grc":
                self.total_lines += 1
                self._cur_card["grc"].append(" ")  # type: ignore[union-attr]
            elif tag == "p" and "eng-p" in cls_tokens and self._cur_col in ("eng3", "eng4"):
                self._cur_card[self._cur_col].append(" ")  # type: ignore[union-attr]

        if cls_tokens & self.SKIP_CLASSES:
            self._skip_depth += 1
            self._stack.append((tag, "skip"))
        else:
            self._stack.append((tag, ""))

    def handle_endtag(self, tag: str) -> None:
        if tag in self.VOID_TAGS or not self._stack:
            return
        _, role = self._stack.pop()
        if role == "skip" and self._skip_depth > 0:
            self._skip_depth -= 1
        elif role == "col":
            self._cur_col = ""
        elif role == "card" and self._cur_card is not None:
            start_l = int(self._cur_card["start"])  # type: ignore[arg-type]
            end_l = int(self._cur_card["end"])  # type: ignore[arg-type]
            card_n = str(self._cur_card["card_n"])
            grc_t = clean_ws("".join(self._cur_card["grc"]))  # type: ignore[arg-type]
            e3_t = clean_ws("".join(self._cur_card["eng3"]))  # type: ignore[arg-type]
            e4_t = clean_ws("".join(self._cur_card["eng4"]))  # type: ignore[arg-type]
            if e3_t == "—":
                e3_t = ""
            if e4_t == "—":
                e4_t = ""
            row: list[object] = [start_l, end_l, grc_t, e3_t, e4_t]
            if card_n != str(start_l):
                row.append(card_n)
            self.cards.append(row)
            self._cur_card = None
            self._cur_col = ""

    def handle_data(self, data: str) -> None:
        if self._cur_card is not None and self._cur_col and self._skip_depth == 0:
            self._cur_card[self._cur_col].append(data)  # type: ignore[union-attr]


def scan_books(
    html_dir: Path,
) -> tuple[dict[str, list[dict[str, object]]], list[dict[str, object]], list[list[list[object]]]]:
    books_by_slug: dict[str, list[dict[str, object]]] = {"iliad": [], "odyssey": []}
    index_docs: list[dict[str, object]] = []
    index_cards: list[list[list[object]]] = []

    for spec in WORKS_SPEC:
        slug = str(spec["slug"])
        en_title = str(spec["en_title"])
        grc_title = str(spec["grc_title"])

        for book_num in range(1, 25):
            fname = f"{slug}_{book_num:02d}.html"
            fpath = html_dir / fname
            if not fpath.exists():
                continue

            parser = BookSearchExtractor()
            parser.feed(fpath.read_text(encoding="utf-8"))
            parser.close()

            alpha_en, grc_book = book_greek_label(slug, book_num)
            info = {
                "work": slug,
                "en": en_title,
                "grc": grc_title,
                "book": book_num,
                "alpha": alpha_en,
                "grc_book": grc_book,
                "lines": parser.total_lines,
                "cards": len(parser.cards),
                "href": fname,
            }
            books_by_slug[slug].append(info)
            index_docs.append({
                "work": slug,
                "en": en_title,
                "grc": grc_title,
                "book": book_num,
                "lines": parser.total_lines,
                "href": fname,
            })
            index_cards.append(parser.cards)

    return books_by_slug, index_docs, index_cards


def build_catalogue_columns_html(books_by_slug: dict[str, list[dict[str, object]]]) -> str:
    cols_html: list[str] = []

    for spec in WORKS_SPEC:
        slug = str(spec["slug"])
        en_title = str(spec["en_title"])
        grc_title = str(spec["grc_title"])
        ko_title = str(spec["ko_title"])
        items = books_by_slug.get(slug, [])
        total_lines = sum(int(x["lines"]) for x in items)

        # 3열 8행 (1–8 | 9–16 | 17–24)
        chunks = [items[0:8], items[8:16], items[16:24]]

        def render_sublist(sub_items: list[dict[str, object]], col_idx: int, start_num: int) -> str:
            lis: list[str] = []
            for it in sub_items:
                bnum = int(it["book"])
                alpha_en = str(it["alpha"])
                grc_book = str(it["grc_book"])
                lines = int(it["lines"])
                href = str(it["href"])
                lis.append(
                    f"""            <li class="book-item">
              <a class="book-card" href="{esc(href)}" title="{esc(en_title)} Book {bnum} ({esc(alpha_en)})">
                <div class="book-body">
                  <div class="book-top">
                    <span class="book-en">Book {bnum}</span>
                    <span class="book-lines">{lines:,} ll.</span>
                  </div>
                  <div class="book-grc" lang="grc">{esc(grc_book)}</div>
                </div>
              </a>
            </li>"""
                )
            cls = "book-list book-subcol" + (" has-divider" if col_idx > 0 else "")
            return f"""          <ol class="{cls}" start="{start_num}">
{chr(10).join(lis)}
          </ol>"""

        subcols_html = "\n".join(
            render_sublist(chunk, idx, idx * 8 + 1) for idx, chunk in enumerate(chunks)
        )

        cols_html.append(
            f"""      <section class="work-column" id="work-{esc(slug)}">
        <div class="column-header">
          <div>
            <h2>{esc(en_title)} <span class="grc-title" lang="grc">{esc(grc_title)}</span></h2>
            <div class="ko-title">{esc(ko_title)} · {total_lines:,} lines</div>
          </div>
          <span class="count">{len(items)} Books</span>
        </div>
        <div class="book-subgrid">
{subcols_html}
        </div>
      </section>"""
        )

    return "\n".join(cols_html)


def build_source_list_html() -> str:
    rows: list[str] = []
    for spec in WORKS_SPEC:
        wid = str(spec["work_id"])
        en_title = str(spec["en_title"])
        grc_title = str(spec["grc_title"])
        for desc, fname in spec["files"]:  # type: ignore[index]
            url = f"{PERSEUS_REPO_BASE}/blob/{PERSEUS_COMMIT_SHA}/data/tlg0012/{wid}/{fname}"
            rows.append(
                f"          <li><strong>{esc(en_title)}</strong> (<span lang=\"grc\">{esc(grc_title)}</span>) — "
                f"{esc(desc)} · "
                f"<a href=\"{esc(url)}\" target=\"_blank\" rel=\"noopener noreferrer\">{esc(fname)}</a></li>"
            )
    return "\n".join(rows)


def build_index_html(books_by_slug: dict[str, list[dict[str, object]]]) -> str:
    credit_html = (
        "Homer, Iliad &amp; Odyssey (ed. D. B. Monro &amp; T. W. Allen, A. T. Murray; "
        "tr. A. T. Murray, Samuel Butler). Perseus Digital Library "
        f"(<a href=\"{esc(PERSEUS_SITE_URL)}\" target=\"_blank\" rel=\"noopener noreferrer\">{esc(PERSEUS_SITE_URL)}</a>)."
    )

    return (
        INDEX_HTML_TEMPLATE
        .replace("__SITE_TITLE__", esc(SITE_TITLE))
        .replace("__SITE_SUBTITLE_PREFIX__", esc(SITE_SUBTITLE_PREFIX))
        .replace("__EDITION_SINCE__", esc(EDITION_SINCE))
        .replace("__CREDIT_HTML__", credit_html)
        .replace("__PERSEUS_FOLDER_PERMALINK__", esc(PERSEUS_FOLDER_PERMALINK))
        .replace("__DEPLOY_URL__", esc(DEPLOY_URL))
        .replace("__THIS_REPO_URL__", esc(THIS_REPO_URL))
        .replace("__COLUMNS_HTML__", build_catalogue_columns_html(books_by_slug))
        .replace("__SOURCE_LIST_ROWS__", build_source_list_html())
    )


def build_search_index_js(docs: list[dict[str, object]], cards: list[list[list[object]]]) -> str:
    payload = json.dumps(
        {"docs": docs, "cards": cards},
        ensure_ascii=False,
        separators=(",", ":"),
    ).replace("</", "<\\/")
    return f"window.HOMER_SEARCH_INDEX={payload};\n"


INDEX_HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="ko">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>__SITE_TITLE__</title>
  <meta name="generator" content="ALEXANDREIA Press TEI-to-HTML Converter (Since __EDITION_SINCE__)">
  <link rel="preconnect" href="https://fonts.googleapis.com">
  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
  <link href="https://fonts.googleapis.com/css2?family=Noto+Sans+KR:wght@400;500;600&family=Noto+Serif:ital,wght@0,400;0,600;1,400&display=swap" rel="stylesheet">
  <style>
    :root {
      --bg: #f3ede0;
      --surface: #faf6ec;
      --border: #d5cab4;
      --divider: #c4b496;
      --border-hover: #204468;
      --text: #252019;
      --text-muted: #625849;
      --accent: #204468;
      --accent-soft: #e6ecf0;
      --greek: #2c261e;
      --num: #857966;
      --shadow: 0 1px 3px rgba(37, 32, 25, 0.06);
      --shadow-hover: 0 4px 12px rgba(32, 68, 104, 0.12);
      --greek-font: "Gentium Plus", "New Athena Unicode", "Noto Serif", "Palatino Linotype", Georgia, serif;
      --ui-font: "Noto Sans KR", -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
    }

    * { box-sizing: border-box; }
    html { scroll-behavior: smooth; }
    body {
      margin: 0;
      padding: 0;
      background-color: var(--bg);
      color: var(--text);
      font-family: var(--ui-font);
      line-height: 1.5;
      -webkit-font-smoothing: antialiased;
    }

    .container {
      max-width: 1360px;
      margin: 0 auto;
      padding: 0 1.25rem 3.5rem;
    }

    /* 상단 스티키 헤더 + 검색창 */
    .header-top {
      position: sticky;
      top: 0;
      z-index: 150;
      display: flex;
      flex-wrap: wrap;
      align-items: flex-end;
      justify-content: space-between;
      gap: 0.75rem 1rem;
      margin: 0 -1.25rem;
      padding: 1.25rem 1.25rem 0.9rem;
      background-color: var(--bg);
      backdrop-filter: blur(6px);
      border-bottom: 1px solid var(--border);
      transition: box-shadow 0.16s ease, border-color 0.16s ease;
    }
    .header-top.is-scrolled {
      border-bottom-color: #c5b89e;
      box-shadow: 0 4px 14px rgba(37, 32, 25, 0.10);
    }
    .header-top.has-stuck-subbar { border-bottom-color: var(--border); box-shadow: none; }

    .brand-home { cursor: pointer; user-select: none; }
    .brand-home:hover h1 { color: var(--accent); }
    .brand-home h1 {
      margin: 0;
      font-family: "Noto Serif", Georgia, "Times New Roman", serif;
      font-size: 1.9rem;
      font-weight: 600;
      letter-spacing: -0.01em;
      color: var(--text);
      transition: color 0.14s ease;
    }
    .brand-home .subtitle {
      margin: 0.25rem 0 0;
      color: var(--text-muted);
      font-size: 0.94rem;
      font-family: "Noto Serif", "Noto Sans KR", Georgia, serif;
    }

    .site-meta-header {
      border-bottom: 2px solid var(--accent);
      padding-bottom: 1.1rem;
      margin-bottom: 1.55rem;
    }

    /* 검색창 */
    .search-box { width: 650px; max-width: 100%; margin-left: auto; position: relative; }
    .search-input-wrap { display: flex; align-items: stretch; gap: 0.32rem; }
    .search-field { position: relative; flex: 1; min-width: 0; display: flex; align-items: center; }
    .search-icon {
      position: absolute; left: 0.65rem; width: 14px; height: 14px;
      color: var(--text-muted); pointer-events: none; flex-shrink: 0;
    }
    .search-box input {
      width: 100%; min-width: 0;
      padding: 0.42rem 0.65rem 0.42rem 1.95rem;
      border: 1px solid var(--border); border-radius: 8px;
      background: var(--surface); color: var(--text);
      font-size: 0.9rem; font-family: var(--greek-font); outline: none;
      transition: border-color 0.15s ease, box-shadow 0.15s ease;
    }
    .search-box input::placeholder { font-family: var(--ui-font); font-size: 0.8rem; color: var(--text-muted); }
    .search-box input:focus { border-color: var(--accent); box-shadow: 0 0 0 3px rgba(32, 68, 104, 0.14); }
    .greek-mode-btn {
      flex-shrink: 0; padding: 0 0.56rem;
      border: 1px solid var(--border); border-radius: 8px;
      background: var(--surface); color: var(--text-muted);
      font-family: "Noto Serif", Georgia, serif; font-size: 0.84rem; font-weight: 600;
      cursor: pointer; user-select: none;
    }
    .greek-mode-btn:hover { border-color: var(--accent); color: var(--accent); }
    .greek-mode-btn.active { background: var(--accent); border-color: var(--accent); color: #faf6ec; }
    .search-mode-seg {
      flex-shrink: 0; display: inline-flex;
      border: 1px solid var(--border); border-radius: 8px;
      overflow: hidden; background: var(--surface); transition: opacity 0.14s ease;
    }
    .search-mode-seg.is-disabled { opacity: 0.45; pointer-events: none; }
    .search-mode-seg .seg-btn {
      border: none; border-radius: 0; background: transparent; color: var(--text-muted);
      padding: 0 0.52rem; font-family: var(--ui-font); font-size: 0.78rem; font-weight: 500;
      cursor: pointer; user-select: none;
    }
    .search-mode-seg .seg-btn + .seg-btn { border-left: 1px solid var(--border); }
    .search-mode-seg .seg-btn:hover:not(.active) { background: var(--accent-soft); color: var(--accent); }
    .search-mode-seg .seg-btn.active { background: var(--accent); color: #faf6ec; font-weight: 600; }
    .search-submit-btn {
      flex-shrink: 0; padding: 0 0.78rem;
      border: 1px solid var(--accent); border-radius: 8px;
      background: var(--accent); color: #faf6ec;
      font-family: var(--ui-font); font-size: 0.8rem; font-weight: 600;
      cursor: pointer; user-select: none;
    }
    .search-submit-btn:hover { background: #173350; border-color: #173350; }

    .greek-keymap-hint,
    .latin-help-hint {
      display: none;
      position: absolute;
      top: calc(100% + 0.35rem);
      left: 0; right: 0; z-index: 50;
      flex-wrap: wrap;
      align-items: center;
      gap: 0.25rem 0.55rem;
      padding: 0.42rem 0.68rem;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 6px;
      box-shadow: 0 4px 12px rgba(37, 32, 25, 0.10);
      font-size: 0.73rem;
      color: var(--text-muted);
      line-height: 1.45;
    }
    .greek-keymap-hint::before,
    .latin-help-hint::before { content: ""; position: absolute; left: 0; right: 0; top: -0.45rem; height: 0.45rem; }
    .search-box.greek-on.hint-open .greek-keymap-hint,
    .search-box.greek-on:has(.greek-mode-btn:hover) .greek-keymap-hint,
    .search-box.greek-on .greek-keymap-hint:hover { display: flex; }
    .search-box.latin-on.hint-open .latin-help-hint,
    .search-box.latin-on:has(.greek-mode-btn:hover) .latin-help-hint,
    .search-box.latin-on .latin-help-hint:hover { display: flex; }
    .greek-keymap-hint b,
    .latin-help-hint b { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; color: var(--accent); font-weight: 600; }
    .hint-sep { color: #b9ac95; }

    .sources {
      margin-top: 0.85rem;
      display: flex;
      flex-direction: column;
      gap: 0.25rem;
      font-size: 0.82rem;
      color: var(--text-muted);
    }
    .source-row { display: flex; flex-wrap: wrap; align-items: baseline; gap: 0.45rem; }
    .source-label { font-weight: 600; color: var(--text); min-width: 128px; }
    .source-val { flex: 1; min-width: 200px; }
    .sources a { color: var(--accent); text-decoration: none; word-break: break-all; }
    .sources a:hover { text-decoration: underline; }

    /* 전집 검색 결과 패널 */
    .search-panel { display: none; margin-bottom: 1.5rem; }
    .search-panel.active { display: block; }
    .search-sticky-bar {
      position: sticky;
      top: calc(var(--header-h, 76px) - 1px);
      z-index: 120;
      background: rgba(243, 237, 224, 0.98);
      backdrop-filter: blur(6px);
      margin: 0 -1.25rem 1rem;
      padding: 10px 1.25rem;
      border-top: 1px solid var(--border);
      border-bottom: 1px solid var(--border);
      transition: box-shadow 0.16s ease, border-color 0.16s ease;
    }
    .search-sticky-bar.is-stuck { border-bottom-color: #c5b89e; box-shadow: 0 5px 14px rgba(37, 32, 25, 0.11); }
    .search-bar-meta {
      display: flex; flex-wrap: wrap; align-items: center;
      justify-content: space-between; gap: 0.55rem 0.9rem;
      font-size: 0.84rem; line-height: 1.45;
    }
    .search-status { font-weight: 500; color: var(--text); display: flex; flex-wrap: wrap; align-items: baseline; line-height: 1.5; }
    .status-prefix { color: var(--text-muted); font-weight: 500; margin-right: 0.32em; }
    .status-query { font-family: var(--greek-font); font-weight: 700; color: var(--text); font-size: 1.04em; }
    .status-lemma-note { color: var(--text-muted); font-weight: 500; margin-left: 0.28em; }
    .status-lemma-grc { font-family: var(--greek-font); font-weight: 600; color: var(--text); }
    .status-sep { color: #a89c87; font-weight: 400; margin: 0 0.34em; }
    .status-stats { font-weight: 600; color: var(--text); }
    .status-empty { color: var(--text-muted); font-weight: 500; }

    .search-controls { display: flex; flex-wrap: wrap; align-items: center; gap: 0.45rem; }
    .search-controls select {
      border: 1px solid var(--border); border-radius: 6px;
      background: var(--surface); color: var(--text);
      padding: 0.24rem 0.52rem; font-size: 0.8rem; font-family: inherit;
      max-width: 245px;
    }
    .search-controls select.is-hidden { display: none; }
    .search-controls .filter-toggle-btn {
      border: 1px solid var(--border); background: var(--surface); color: var(--text-muted);
      padding: 0.24rem 0.6rem; border-radius: 6px; cursor: pointer;
      font-size: 0.8rem; font-family: inherit; user-select: none;
    }
    .search-controls .filter-toggle-btn:hover { border-color: var(--accent); color: var(--accent); }
    .search-controls .filter-toggle-btn.active { background: var(--accent); border-color: var(--accent); color: #faf6ec; font-weight: 500; }
    .search-controls .filter-toggle-btn.is-hidden { display: none; }
    .search-controls button.reset-btn {
      border: 1px solid var(--border); background: var(--surface); color: var(--text);
      padding: 0.24rem 0.62rem; border-radius: 6px; cursor: pointer;
      font-size: 0.8rem; font-family: inherit;
    }
    .search-controls button.reset-btn:hover { border-color: var(--accent); color: var(--accent); }

    .lemma-matches-strip {
      display: none; flex-wrap: wrap; align-items: center; gap: 0.42rem;
      padding: 0.55rem 0.85rem; background: #f5ebd2;
      border: 1px solid #d9c8a0; border-left: 3px solid #b8924a;
      border-radius: 8px; margin-bottom: 0.58rem; font-size: 0.82rem;
    }
    .lemma-matches-strip.visible { display: flex; }
    .lemma-matches-label { font-weight: 600; color: #593e10; margin-right: 0.2rem; }
    .lemma-chip-btn {
      display: inline-flex; align-items: baseline; gap: 0.32rem;
      padding: 0.18rem 0.6rem; background: var(--surface);
      border: 1px solid #d2c198; border-radius: 999px;
      color: var(--text); font-family: var(--ui-font); font-size: 0.8rem; cursor: pointer;
    }
    .lemma-chip-btn:hover { border-color: var(--accent); color: var(--accent); }
    .lemma-chip-btn.active { background: var(--accent); border-color: var(--accent); color: #faf6ec; }
    .lemma-chip-btn .chip-grc { font-family: var(--greek-font); font-weight: 600; font-size: 0.94rem; }
    .lemma-chip-btn .chip-meta { font-size: 0.74rem; opacity: 0.82; }

    .ref-jump-strip {
      display: none; flex-wrap: wrap; align-items: center; gap: 0.45rem;
      padding: 0.65rem 0.9rem; background: var(--accent-soft);
      border: 1px solid #bccad6; border-radius: 8px;
      margin-bottom: 1rem; font-size: 0.84rem;
    }
    .ref-jump-strip.visible { display: flex; }
    .ref-jump-label { font-weight: 600; color: var(--accent); margin-right: 0.2rem; }
    .ref-jump-chip {
      display: inline-flex; align-items: baseline; gap: 0.35rem;
      padding: 0.22rem 0.7rem; background: var(--surface);
      border: 1px solid #b8c7d4; border-radius: 999px;
      text-decoration: none; color: var(--text); font-weight: 600;
      font-family: "Noto Serif", Georgia, serif;
    }
    .ref-jump-chip:hover { border-color: var(--accent); color: var(--accent); }

    .search-doc-group {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 0.85rem 1rem;
      margin-bottom: 0.9rem;
    }
    .search-doc-head {
      display: flex; flex-wrap: wrap; align-items: baseline;
      justify-content: space-between; gap: 0.5rem;
      padding-bottom: 0.5rem; margin-bottom: 0.6rem;
      border-bottom: 1px solid #e0d7c5;
    }
    .search-doc-title {
      display: inline-flex; flex-wrap: wrap; align-items: baseline;
      gap: 0.5rem; text-decoration: none; color: var(--accent);
    }
    .search-doc-title:hover .doc-en { text-decoration: underline; }
    .search-doc-title .doc-en { font-family: "Noto Serif", Georgia, serif; font-size: 1.03rem; font-weight: 600; }
    .search-doc-title .doc-grc { font-family: "Noto Serif", "Gentium Plus", serif; font-size: 0.94rem; color: var(--greek); }
    .search-doc-count {
      font-size: 0.76rem; font-weight: 600; color: var(--accent);
      background: var(--accent-soft); padding: 0.12rem 0.5rem; border-radius: 999px;
    }

    .hit-list { list-style: none; margin: 0; padding: 0; display: flex; flex-direction: column; gap: 0.42rem; }
    .hit-link {
      display: flex; align-items: baseline; gap: 0.55rem;
      padding: 0.45rem 0.6rem; border-radius: 6px;
      text-decoration: none; color: var(--text);
      transition: background-color 0.12s ease;
    }
    .hit-link:hover { background: #efe8d8; }
    .hit-badges { display: inline-flex; align-items: center; gap: 4px; flex-shrink: 0; }
    .hit-sec {
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.76rem; font-weight: 700; color: #366590;
      background: #e6ecf0; padding: 1px 6px; border-radius: 4px;
    }
    .hit-trans-tag {
      font-family: var(--ui-font);
      font-size: 0.7rem; font-weight: 600;
      color: #5b4d38; background: #ede4d1;
      padding: 1px 6px; border-radius: 4px;
    }
    .hit-snippet {
      font-family: var(--greek-font);
      font-size: 1rem; line-height: 1.58; color: #2c261e; word-break: break-word;
    }
    .hit-snippet mark { background: #f3de8a; color: #1c1813; padding: 0 2px; border-radius: 3px; font-weight: 600; }

    .load-more-wrap { text-align: center; margin-top: 1rem; }
    .load-more-btn {
      border: 1px solid var(--accent); background: var(--surface); color: var(--accent);
      padding: 0.45rem 1.25rem; border-radius: 8px; cursor: pointer;
      font-size: 0.86rem; font-weight: 600; font-family: inherit;
    }
    .load-more-btn:hover { background: var(--accent-soft); }
    .search-notice {
      padding: 1.25rem; text-align: center; color: var(--text-muted);
      background: var(--surface); border: 1px solid var(--border);
      border-radius: 10px; font-size: 0.9rem;
    }

    /* 좌우 2단(Iliad | Odyssey) + 각 박스 내부 3열 8행 & 중앙 여백 세로선 */
    .columns-grid {
      display: grid;
      grid-template-columns: repeat(2, minmax(0, 1fr));
      gap: 1.4rem;
      align-items: start;
    }
    .columns-grid.hidden { display: none; }

    .work-column {
      background: rgba(250, 246, 236, 0.65);
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 1.05rem 1.05rem 1.15rem;
    }
    .column-header {
      display: flex;
      align-items: flex-start;
      justify-content: space-between;
      gap: 0.75rem;
      border-bottom: 2px solid var(--accent);
      padding-bottom: 0.65rem;
      margin-bottom: 0.9rem;
    }
    .column-header h2 {
      margin: 0;
      font-family: "Noto Serif", Georgia, serif;
      font-size: 1.3rem;
      font-weight: 600;
      color: var(--accent);
      line-height: 1.25;
    }
    .column-header .grc-title {
      font-weight: 400;
      color: var(--greek);
      margin-left: 0.4rem;
      font-size: 1.08rem;
    }
    .column-header .ko-title {
      margin-top: 0.16rem;
      font-size: 0.83rem;
      font-weight: 500;
      color: var(--text-muted);
    }
    .column-header .count {
      font-size: 0.78rem;
      font-weight: 600;
      color: var(--accent);
      background: var(--accent-soft);
      padding: 0.16rem 0.58rem;
      border-radius: 999px;
      flex-shrink: 0;
      margin-top: 0.1rem;
    }

    /* 3열 8행 그리드: 열 사이 넓은 틈 정중앙에 세로 구분선 배치 */
    .book-subgrid {
      display: grid;
      grid-template-columns: repeat(3, minmax(0, 1fr));
      column-gap: 1.5rem;
      align-items: start;
    }
    .book-list {
      list-style: none;
      margin: 0;
      padding: 0;
      display: flex;
      flex-direction: column;
      gap: 0.5rem;
      position: relative;
    }
    .book-subcol.has-divider::before {
      content: "";
      position: absolute;
      left: -0.75rem;
      top: 4px;
      bottom: 4px;
      width: 1px;
      background: var(--divider);
      pointer-events: none;
    }

    /* 플라톤 카드와 통일된 2줄 카드 (윗줄 Book N / 행수, 아랫줄 Ἰλιάδος Α / Ὀδυσσείας α) */
    .book-card {
      display: block;
      padding: 0.56rem 0.72rem;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 7px;
      text-decoration: none;
      color: inherit;
      box-shadow: var(--shadow);
      transition: transform 0.14s ease, border-color 0.14s ease, box-shadow 0.14s ease;
    }
    .book-card:hover {
      transform: translateY(-1px);
      border-color: var(--border-hover);
      box-shadow: var(--shadow-hover);
    }
    .book-body {
      min-width: 0;
    }
    .book-top {
      display: flex;
      align-items: baseline;
      justify-content: space-between;
      gap: 0.35rem;
    }
    .book-en {
      font-family: "Noto Serif", Georgia, serif;
      font-size: 0.94rem;
      font-weight: 600;
      color: var(--text);
      line-height: 1.28;
      white-space: nowrap;
    }
    .book-lines {
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
      font-size: 0.7rem;
      color: var(--text-muted);
      flex-shrink: 0;
    }
    .book-grc {
      margin-top: 0.14rem;
      font-family: "Noto Serif", "Gentium Plus", "Palatino Linotype", "Times New Roman", serif;
      font-size: 0.89rem;
      color: var(--greek);
      line-height: 1.3;
      white-space: nowrap;
    }

    /* 원본 XML 목록 */
    .source-list-details {
      margin-top: 2rem;
      padding: 0.85rem 1.05rem;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 8px;
      font-size: 0.82rem;
      color: var(--text-muted);
    }
    .source-list-details summary { cursor: pointer; font-weight: 600; color: var(--text); }
    .source-list-details ul { margin: 0.75rem 0 0; padding-left: 1.25rem; }
    .source-list-details li { margin-bottom: 0.32rem; }
    .source-list-details a {
      color: var(--accent); text-decoration: none;
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 0.78rem;
    }
    .source-list-details a:hover { text-decoration: underline; }

    /* 푸터 */
    footer {
      margin-top: 2.25rem;
      padding-top: 1rem;
      border-top: 1px solid var(--border);
      color: var(--text-muted);
      font-size: 0.8rem;
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: baseline;
      gap: 0.5rem 1.5rem;
    }
    .footer-left, .footer-links { display: flex; flex-wrap: wrap; align-items: baseline; gap: 0.45rem; }
    .footer-links { margin-left: auto; justify-content: flex-end; text-align: right; }
    footer a { color: var(--accent); text-decoration: none; }
    footer a:hover { text-decoration: underline; }

    @media (max-width: 1180px) {
      .columns-grid { grid-template-columns: 1fr; }
    }
    @media (max-width: 720px) {
      .container { padding: 0 0.95rem 2.5rem; }
      .header-top { margin: 0 -0.95rem; padding: 0.55rem 0.95rem; gap: 0.4rem; }
      .brand-home h1 { font-size: 1.3rem; line-height: 1.2; }
      .brand-home .subtitle { margin-top: 0.08rem; font-size: 0.78rem; }
      .search-box { width: 100%; }
      .search-sticky-bar { margin: 0 -0.95rem 0.75rem; padding: 0.5rem 0.95rem; }
      .search-input-wrap { flex-wrap: wrap; gap: 0.28rem; }
      .search-field { flex: 1 1 160px; }
      .source-label { min-width: auto; }
      .hit-link { flex-direction: column; gap: 0.25rem; }
    }
    @media (max-width: 620px) {
      .book-subgrid {
        grid-template-columns: 1fr;
        row-gap: 0.5rem;
      }
      .book-subcol.has-divider::before { display: none; }
    }
  </style>
</head>
<body>
  <div class="container">
    <div class="header-top" id="headerTop">
      <div class="brand-home" id="brandHome" role="button" tabindex="0" title="목록으로 돌아가기 및 검색 초기화">
        <h1>__SITE_TITLE__</h1>
        <p class="subtitle">__SITE_SUBTITLE_PREFIX__</p>
      </div>
      <div class="search-box greek-on" id="searchBox">
        <form class="search-input-wrap" id="searchForm">
          <div class="search-mode-seg" id="searchModeSeg" role="group" aria-label="Search mode">
            <button type="button" class="seg-btn" data-mode="exact" aria-pressed="false" title="Exact spelling match">Exact Match</button>
            <button type="button" class="seg-btn active" data-mode="lemma" aria-pressed="true" title="Search all inflected forms of the same lemma">Lemma Search</button>
          </div>
          <div class="search-field">
            <svg class="search-icon" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
              <circle cx="11" cy="11" r="7.5"></circle>
              <line x1="20.5" y1="20.5" x2="16.35" y2="16.35"></line>
            </svg>
            <input
              type="search"
              id="filterInput"
              placeholder="Search by lemma..."
              aria-label="Search full text of Iliad and Odyssey"
              autocomplete="off"
              spellcheck="false"
            >
          </div>
          <button
            type="button"
            id="greekModeBtn"
            class="greek-mode-btn active"
            aria-pressed="true"
            title="Greek Beta Code ON (hover for keymap, click for English/References)"
          >αβγ</button>
          <button type="submit" id="searchSubmitBtn" class="search-submit-btn">Search</button>
        </form>
        <div class="latin-help-hint" id="latinHelpHint" aria-hidden="true" onmousedown="event.preventDefault()">
          <span><b>English search:</b> wrath, Achilles, wine-dark</span>
          <span class="hint-sep">|</span>
          <span><b>Jump to line:</b> Il. 1.1, Od. 9.366, Iliad 6</span>
        </div>
        <div class="greek-keymap-hint" id="greekKeymapHint" aria-hidden="true" onmousedown="event.preventDefault()">
          <span><b>h</b>=η</span>
          <span><b>q</b>=θ</span>
          <span><b>c</b>=ξ</span>
          <span><b>u</b>=υ</span>
          <span><b>f</b>=φ</span>
          <span><b>x</b>=χ</span>
          <span><b>y</b>=ψ</span>
          <span><b>w</b>=ω</span>
          <span class="hint-sep">|</span>
          <span><b>)</b> ʼ</span>
          <span><b>(</b> ʻ</span>
          <span><b>/</b> ´</span>
          <span><b>\</b> `</span>
          <span><b>=</b> ˜</span>
          <span><b>|</b> ͺ</span>
        </div>
      </div>
    </div>

    <header class="site-meta-header">
      <div class="sources">
        <div class="source-row">
          <span class="source-label">Credit</span>
          <span class="source-val">__CREDIT_HTML__</span>
        </div>
        <div class="source-row">
          <span class="source-label">Original Source</span>
          <span class="source-val"><a href="__PERSEUS_FOLDER_PERMALINK__" target="_blank" rel="noopener noreferrer">__PERSEUS_FOLDER_PERMALINK__</a></span>
        </div>
        <div class="source-row">
          <span class="source-label">This Repository</span>
          <span class="source-val"><a href="__DEPLOY_URL__" target="_blank" rel="noopener noreferrer">__DEPLOY_URL__</a> · <a href="__THIS_REPO_URL__" target="_blank" rel="noopener noreferrer">__THIS_REPO_URL__</a></span>
        </div>
      </div>
    </header>

    <main>
      <section class="search-panel" id="searchPanel" aria-live="polite">
        <div class="search-sticky-bar" id="searchStickyBar">
          <div class="lemma-matches-strip" id="lemmaMatchesStrip"></div>
          <div class="search-bar-meta">
            <div class="search-status" id="searchStatus"></div>
            <div class="search-controls">
              <select id="searchTransFilter" class="is-hidden" aria-label="Filter by translation">
                <option value="both">Both Translations</option>
                <option value="murray">A. T. Murray</option>
                <option value="butler">Samuel Butler</option>
              </select>
              <select id="searchWorkFilter" aria-label="Filter by work or book">
                <option value="all">All Books</option>
              </select>
              <button type="button" id="optExact" class="filter-toggle-btn" aria-pressed="false">Exact Diacritics</button>
              <button type="button" id="optWord" class="filter-toggle-btn" aria-pressed="false">Whole Word</button>
              <button type="button" id="clearSearchBtn" class="reset-btn">Reset</button>
            </div>
          </div>
        </div>
        <div class="ref-jump-strip" id="refJumpStrip"></div>
        <div id="searchResults"></div>
      </section>

      <div class="columns-grid" id="catalogue">
__COLUMNS_HTML__
      </div>

      <details class="source-list-details">
        <summary>Perseus Source Files</summary>
        <ul>
__SOURCE_LIST_ROWS__
        </ul>
      </details>
    </main>

    <footer>
      <div class="footer-left">
        <span><b>Related Sites :</b></span>
        <a href="https://classicaholic.synology.me/" target="_blank" rel="noopener noreferrer">ALEXANDREIA</a>
        <span>·</span>
        <a href="https://classicaholic.synology.me/Plato/" target="_blank" rel="noopener noreferrer">Plato’s Dialogues</a>
        <span>·</span>
        <a href="https://classicaholic.synology.me/Lexicon/" target="_blank" rel="noopener noreferrer">Ancient Greek Lexicon</a>
      </div>
      <div class="footer-links">
        <span>ALEXANDREIA Press</span>
        <span>·</span>
        <span>Est. 2022</span>
        <span>·</span>
        <a href="mailto:alexandreia.press@gmail.com">alexandreia.press@gmail.com</a>
      </div>
    </footer>
  </div>

  <script>
    (function () {
      const API_LOOKUP_URL = "/morpheus/lookup";
      const DIORISIS_JS_URL = "diorisis_lemmas.js";
      const PAGE_SIZE = 120;

      const headerTop = document.getElementById("headerTop");
      const brandHome = document.getElementById("brandHome");
      const searchBox = document.getElementById("searchBox");
      const searchForm = document.getElementById("searchForm");
      const input = document.getElementById("filterInput");
      const greekModeBtn = document.getElementById("greekModeBtn");
      const searchModeSeg = document.getElementById("searchModeSeg");
      const segButtons = searchModeSeg ? Array.from(searchModeSeg.querySelectorAll(".seg-btn")) : [];
      const catalogue = document.getElementById("catalogue");
      const searchPanel = document.getElementById("searchPanel");
      const searchStickyBar = document.getElementById("searchStickyBar");
      const searchStatus = document.getElementById("searchStatus");
      const searchTransFilter = document.getElementById("searchTransFilter");
      const searchWorkFilter = document.getElementById("searchWorkFilter");
      const optExact = document.getElementById("optExact");
      const optWord = document.getElementById("optWord");
      const clearSearchBtn = document.getElementById("clearSearchBtn");
      const lemmaMatchesStrip = document.getElementById("lemmaMatchesStrip");
      const refJumpStrip = document.getElementById("refJumpStrip");
      const searchResults = document.getElementById("searchResults");

      function syncHeaderMetrics() {
        if (!headerTop) return;
        document.documentElement.style.setProperty("--header-h", Math.floor(headerTop.getBoundingClientRect().height) + "px");
      }
      function updateStickyState() {
        if (!headerTop) return;
        syncHeaderMetrics();
        headerTop.classList.toggle("is-scrolled", window.scrollY > 4);
        let subStuck = false;
        if (searchStickyBar && searchPanel.classList.contains("active")) {
          subStuck = searchStickyBar.getBoundingClientRect().top <= headerTop.getBoundingClientRect().bottom + 1;
          searchStickyBar.classList.toggle("is-stuck", subStuck);
        } else if (searchStickyBar) {
          searchStickyBar.classList.remove("is-stuck");
        }
        headerTop.classList.toggle("has-stuck-subbar", subStuck);
      }
      window.addEventListener("scroll", updateStickyState, { passive: true });
      window.addEventListener("resize", updateStickyState);
      if (typeof ResizeObserver !== "undefined" && headerTop) new ResizeObserver(updateStickyState).observe(headerTop);
      updateStickyState();

      // Hover-only keymap / help hint
      (function setupHoverHints() {
        const gHint = document.getElementById("greekKeymapHint");
        const lHint = document.getElementById("latinHelpHint");
        let hideTimer = null;
        const openHint = () => { clearTimeout(hideTimer); searchBox.classList.add("hint-open"); };
        const closeSoon = () => { clearTimeout(hideTimer); hideTimer = setTimeout(() => searchBox.classList.remove("hint-open"), 150); };
        [greekModeBtn, gHint, lHint].forEach((el) => {
          if (!el) return;
          el.addEventListener("mouseenter", openHint);
          el.addEventListener("mouseleave", closeSoon);
        });
      })();

      const WORD_CHAR_RE = /[A-Za-z0-9\u0370-\u03FF\u1F00-\u1FFF]/;
      const GREEK_LETTER_RE = /[\u0370-\u03FF\u1F00-\u1FFF]/;
      const APOSTROPHE_RE = /[\u02BC'\u2019\u1FBD\u1FBF]/;

      const BETA_LETTER_MAP = {
        a: "α", b: "β", c: "ξ", d: "δ", e: "ε", f: "φ", g: "γ", h: "η",
        i: "ι", j: "ς", k: "κ", l: "λ", m: "μ", n: "ν", o: "ο", p: "π",
        q: "θ", r: "ρ", s: "σ", t: "τ", u: "υ", v: "ϝ", w: "ω", x: "χ",
        y: "ψ", z: "ζ",
        A: "Α", B: "Β", C: "Ξ", D: "Δ", E: "Ε", F: "Φ", G: "Γ", H: "Η",
        I: "Ι", J: "Σ", K: "Κ", L: "Λ", M: "Μ", N: "Ν", O: "Ο", P: "Π",
        Q: "Θ", R: "Ρ", S: "Σ", T: "Τ", U: "Υ", V: "Ϝ", W: "Ω", X: "Χ",
        Y: "Ψ", Z: "Ζ"
      };
      const BETA_DIACRITIC_MAP = {
        ")": "\u0313", "(": "\u0314", "/": "\u0301", "\\": "\u0300",
        "=": "\u0342", "+": "\u0308", "|": "\u0345"
      };
      const GREEK_VOWEL_BASES = new Set(["α", "ε", "η", "ι", "ο", "υ", "ω", "Α", "Ε", "Η", "Ι", "Ο", "Υ", "Ω"]);
      const IOTA_SUB_BASES = new Set(["α", "η", "ω", "Α", "Η", "Ω"]);
      const COMBINING_ORDER = {
        "\u0313": 1, "\u0314": 1, "\u0308": 1,
        "\u0301": 2, "\u0300": 2, "\u0342": 2,
        "\u0345": 3
      };

      let greekInputEnabled = true;
      let searchMode = "lemma";
      let isExactOpt = false;
      let isWordOpt = false;
      let isComposing = false;
      let debounceTimer = null;

      let indexState = "idle";
      let indexPromise = null;
      let diorisisPromise = null;
      let diorisisReverseMap = null;
      let activeLemmaController = null;
      const lemmaApiCache = new Map();

      let normGrcFold = null;
      let normGrcExact = null;
      let normEng3Fold = null;
      let normEng4Fold = null;

      let lastQueryRaw = "";
      let lastMatches = [];
      let shownLimit = PAGE_SIZE;
      let activeLemmaGroups = [];
      let selectedLemmaIdx = -1;
      let activeLemmaFormSet = null;
      let lemmaFallbackNotice = "";
      let currentIsEnglishQuery = false;

      function escHtml(s) {
        return String(s || "").replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
      }
      function cleanGreekWord(str) {
        return String(str || "").trim().normalize("NFD").replace(/[\u0304\u0306]/g, "").normalize("NFC");
      }
      function normalizeFold(str) {
        return String(str || "")
          .replace(/[\u02BC'\u2019\u1FBD\u1FBF]/g, "")
          .normalize("NFD")
          .replace(/[\u0300-\u036F]/g, "")
          .toLowerCase()
          .replace(/\u03C2/g, "\u03C3")
          .replace(/\s+/g, " ");
      }
      function normalizeExact(str) {
        return String(str || "")
          .normalize("NFC")
          .replace(/['\u2019\u1FBD\u1FBF]/g, "\u02BC")
          .toLowerCase()
          .replace(/\s+/g, " ");
      }
      function buildNormWithMap(str, isExact) {
        const src = isExact ? String(str || "").normalize("NFC") : String(str || "");
        let norm = "";
        const map = [];
        let lastSpace = false;
        for (let i = 0; i < src.length; i++) {
          const ch = src[i];
          if (/\s/.test(ch)) {
            if (!lastSpace) { norm += " "; map.push(i); lastSpace = true; }
            continue;
          }
          if (isExact) {
            lastSpace = false;
            norm += APOSTROPHE_RE.test(ch) ? "\u02BC" : ch.toLowerCase();
            map.push(i);
          } else {
            if (APOSTROPHE_RE.test(ch)) continue;
            const decomp = ch.normalize("NFD");
            for (let k = 0; k < decomp.length; k++) {
              const code = decomp.charCodeAt(k);
              if (code >= 0x0300 && code <= 0x036F) continue;
              let c = decomp[k].toLowerCase();
              if (c === "\u03C2") c = "\u03C3";
              norm += c;
              map.push(i);
              lastSpace = false;
            }
          }
        }
        return { src, norm, map };
      }

      function tryCombineGreekDiacritic(prevChar, mark) {
        if (!prevChar) return null;
        const nfd = prevChar.normalize("NFD");
        const base = nfd[0];
        if (mark === "\u0345" && !IOTA_SUB_BASES.has(base)) return null;
        if ((mark === "\u0313" || mark === "\u0314") && !(GREEK_VOWEL_BASES.has(base) || base === "ρ" || base === "Ρ")) return null;
        if ((mark === "\u0301" || mark === "\u0300" || mark === "\u0342" || mark === "\u0308") && !GREEK_VOWEL_BASES.has(base)) return null;
        const marks = Array.from(nfd.slice(1)).filter((m) => (COMBINING_ORDER[m] || 2) !== (COMBINING_ORDER[mark] || 2));
        marks.push(mark);
        marks.sort((a, b) => (COMBINING_ORDER[a] || 2) - (COMBINING_ORDER[b] || 2));
        return (base + marks.join("")).normalize("NFC");
      }

      function convertBetaInputWithSelection(str, selStart, selEnd) {
        const outChars = [];
        let newStart = selStart, newEnd = selEnd;
        const rec = (idx) => { if (idx === selStart) newStart = outChars.length; if (idx === selEnd) newEnd = outChars.length; };
        for (let i = 0; i < str.length; i++) {
          rec(i);
          const ch = str[i];
          const prevOut = outChars.length ? outChars[outChars.length - 1] : "";
          if (Object.prototype.hasOwnProperty.call(BETA_LETTER_MAP, ch)) {
            outChars.push(BETA_LETTER_MAP[ch]);
          } else if (Object.prototype.hasOwnProperty.call(BETA_DIACRITIC_MAP, ch) && outChars.length > 0) {
            const comb = tryCombineGreekDiacritic(prevOut, BETA_DIACRITIC_MAP[ch]);
            if (comb !== null) outChars[outChars.length - 1] = comb;
            else outChars.push(ch);
          } else {
            outChars.push(ch);
          }
        }
        rec(str.length);
        for (let j = 0; j < outChars.length; j++) {
          const cur = outChars[j];
          if (cur !== "σ" && cur !== "ς") continue;
          const prevG = j > 0 && GREEK_LETTER_RE.test(outChars[j - 1]);
          const nextG = j + 1 < outChars.length && GREEK_LETTER_RE.test(outChars[j + 1]);
          if (cur === "σ" && prevG && !nextG) outChars[j] = "ς";
          else if (cur === "ς" && nextG) outChars[j] = "σ";
        }
        return { text: outChars.join(""), start: newStart, end: newEnd };
      }

      function updatePlaceholder() {
        if (!greekInputEnabled) input.placeholder = "Search English translations or line (e.g. Il. 1.1)...";
        else input.placeholder = searchMode === "lemma" ? "Search by lemma..." : "Search Greek text...";
      }

      function syncFilterControlsVisibility() {
        const isLemma = searchMode === "lemma" && !currentIsEnglishQuery;
        if (optExact) optExact.classList.toggle("is-hidden", isLemma || currentIsEnglishQuery);
        if (optWord) optWord.classList.toggle("is-hidden", isLemma);
        if (searchTransFilter) searchTransFilter.classList.toggle("is-hidden", !currentIsEnglishQuery);
      }

      function setSearchMode(mode, trigger = true) {
        if (mode === "lemma" && !greekInputEnabled) mode = "exact";
        searchMode = mode === "lemma" ? "lemma" : "exact";
        segButtons.forEach((b) => {
          const act = b.getAttribute("data-mode") === searchMode;
          b.classList.toggle("active", act);
          b.setAttribute("aria-pressed", act ? "true" : "false");
        });
        syncFilterControlsVisibility();
        updatePlaceholder();
        if (trigger && input.value.trim()) {
          clearTimeout(debounceTimer);
          runSearch();
        }
      }

      function setGreekMode(on) {
        greekInputEnabled = on;
        greekModeBtn.classList.toggle("active", on);
        greekModeBtn.setAttribute("aria-pressed", on ? "true" : "false");
        greekModeBtn.textContent = on ? "αβγ" : "abc";
        searchBox.classList.toggle("greek-on", on);
        searchBox.classList.toggle("latin-on", !on);
        if (searchModeSeg) {
          searchModeSeg.classList.toggle("is-disabled", !on);
          segButtons.forEach((b) => { b.disabled = !on; });
        }
        if (!on && searchMode === "lemma") setSearchMode("exact", false);
        else { syncFilterControlsVisibility(); updatePlaceholder(); }
      }

      function getDiorisisReverseMap(obj) {
        if (diorisisReverseMap) return diorisisReverseMap;
        if (!obj || typeof obj !== "object") return null;
        const rev = new Map();
        for (const [lemKey, forms] of Object.entries(obj)) {
          if (!Array.isArray(forms)) continue;
          for (const f of forms) {
            if (!f) continue;
            let arr = rev.get(f);
            if (!arr) { arr = []; rev.set(f, arr); }
            arr.push(lemKey);
          }
        }
        diorisisReverseMap = rev;
        return rev;
      }

      function ensureDiorisisLemmas() {
        if (window.DIORISIS_LEMMA_FORMS && typeof window.DIORISIS_LEMMA_FORMS === "object") {
          getDiorisisReverseMap(window.DIORISIS_LEMMA_FORMS);
          return Promise.resolve(window.DIORISIS_LEMMA_FORMS);
        }
        if (diorisisPromise) return diorisisPromise;
        diorisisPromise = new Promise((resolve) => {
          const sc = document.createElement("script");
          sc.src = DIORISIS_JS_URL;
          sc.async = true;
          sc.onload = () => {
            const obj = window.DIORISIS_LEMMA_FORMS || null;
            if (obj) getDiorisisReverseMap(obj);
            resolve(obj);
          };
          sc.onerror = () => resolve(null);
          document.head.appendChild(sc);
        });
        return diorisisPromise;
      }

      function getDiorisisFormsForHeadword(diorisisObj, hw) {
        if (!diorisisObj || typeof diorisisObj !== "object") return [];
        const k1 = normalizeFold(cleanGreekWord(hw)).trim();
        const k2 = normalizeFold(hw).trim();
        const out = new Set();
        if (k1 && Array.isArray(diorisisObj[k1])) diorisisObj[k1].forEach((f) => out.add(f));
        if (k2 && Array.isArray(diorisisObj[k2])) diorisisObj[k2].forEach((f) => out.add(f));
        if (out.size === 0 && k1) {
          const rev = getDiorisisReverseMap(diorisisObj);
          for (const pLem of (rev ? (rev.get(k1) || []) : [])) {
            if (Array.isArray(diorisisObj[pLem])) diorisisObj[pLem].forEach((f) => out.add(f));
          }
        }
        return Array.from(out);
      }

      async function fetchParserMatches(word, signal) {
        if (window.location.protocol === "file:") throw new Error("file://");
        const key = cleanGreekWord(word);
        if (!key) return [];
        if (lemmaApiCache.has(key)) return lemmaApiCache.get(key);
        const res = await fetch(`${API_LOOKUP_URL}?word=${encodeURIComponent(key)}&mode=greek`, signal ? { signal } : undefined);
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        const data = await res.json();
        const matches = Array.isArray(data.matches) ? data.matches : [];
        lemmaApiCache.set(key, matches);
        return matches;
      }

      async function resolveLemmaGroups(rawGreekWord) {
        const cleanQ = cleanGreekWord(rawGreekWord);
        if (!cleanQ) return [];
        if (activeLemmaController) activeLemmaController.abort();
        activeLemmaController = new AbortController();
        const [initialMatches, diorisisObj] = await Promise.all([
          fetchParserMatches(cleanQ, activeLemmaController.signal).catch(() => []),
          ensureDiorisisLemmas(),
        ]);

        const groupMap = new Map();
        const qFold = normalizeFold(cleanQ).trim();

        function upsertGroup(hwRaw, posRaw, seedForms = []) {
          const hw = cleanGreekWord(hwRaw);
          if (!hw) return;
          const hwFold = normalizeFold(hw).trim();
          if (!hwFold) return;
          const pos = (posRaw || "").trim();
          const gKey = `${hwFold}|||${pos}`;
          const dForms = getDiorisisFormsForHeadword(diorisisObj, hw);
          if (!groupMap.has(gKey)) {
            groupMap.set(gKey, { headword: hw, pos, formsSet: new Set([hw, cleanQ, ...seedForms.filter(Boolean), ...dForms.filter(Boolean)]) });
          } else {
            const grp = groupMap.get(gKey);
            seedForms.forEach((f) => { if (f) grp.formsSet.add(f); });
            dForms.forEach((f) => { if (f) grp.formsSet.add(f); });
          }
        }

        for (const m of initialMatches) {
          const hw = cleanGreekWord(m.headword || cleanQ);
          const pForms = (Array.isArray(m.forms) ? m.forms : []).map((f) => cleanGreekWord(typeof f === "string" ? f : (f.form || ""))).filter(Boolean);
          upsertGroup(hw, m.pos || "", pForms);
        }
        if (diorisisObj && qFold) {
          if (Array.isArray(diorisisObj[qFold])) upsertGroup(cleanQ, "", diorisisObj[qFold]);
          const rev = getDiorisisReverseMap(diorisisObj);
          for (const lemKey of (rev ? (rev.get(qFold) || []) : [])) {
            if (Array.isArray(diorisisObj[lemKey])) upsertGroup(lemKey, "", diorisisObj[lemKey]);
          }
        }

        const merged = [];
        const byFold = new Map();
        for (const g of groupMap.values()) {
          const fKey = normalizeFold(g.headword).trim();
          if (!byFold.has(fKey)) byFold.set(fKey, []);
          byFold.get(fKey).push(g);
        }
        for (const list of byFold.values()) {
          const withPos = list.filter((x) => x.pos);
          const noPos = list.filter((x) => !x.pos);
          if (withPos.length && noPos.length) {
            noPos.forEach((np) => np.formsSet.forEach((f) => withPos[0].formsSet.add(f)));
            merged.push(...withPos);
          } else {
            merged.push(...list);
          }
        }
        return merged.map((g) => ({ headword: g.headword, pos: g.pos, forms: Array.from(g.formsSet) }));
      }

      function buildActiveLemmaFormSet(groups, idx) {
        const chosen = idx >= 0 && idx < groups.length ? [groups[idx]] : groups;
        const set = new Set();
        for (const g of chosen) {
          for (const f of g.forms) {
            const norm = normalizeFold(f).trim();
            if (norm) set.add(norm);
          }
        }
        return set;
      }

      function ensureIndex() {
        if (window.HOMER_SEARCH_INDEX && window.HOMER_SEARCH_INDEX.docs) {
          indexState = "ready";
          return Promise.resolve(window.HOMER_SEARCH_INDEX);
        }
        if (indexPromise) return indexPromise;
        indexState = "loading";
        indexPromise = new Promise((resolve, reject) => {
          const sc = document.createElement("script");
          sc.src = "search_index.js";
          sc.async = true;
          sc.onload = () => {
            if (window.HOMER_SEARCH_INDEX && window.HOMER_SEARCH_INDEX.docs) {
              indexState = "ready";
              resolve(window.HOMER_SEARCH_INDEX);
            } else {
              indexState = "error";
              reject(new Error("Invalid search_index.js"));
            }
          };
          sc.onerror = () => {
            indexState = "error";
            reject(new Error("Failed to load search_index.js"));
          };
          document.head.appendChild(sc);
        });
        return indexPromise;
      }

      function getNormCache(data, fieldKey) {
        if (fieldKey === "grc-fold") {
          if (!normGrcFold) normGrcFold = data.cards.map((cs) => cs.map((c) => normalizeFold(c[2])));
          return normGrcFold;
        }
        if (fieldKey === "grc-exact") {
          if (!normGrcExact) normGrcExact = data.cards.map((cs) => cs.map((c) => normalizeExact(c[2])));
          return normGrcExact;
        }
        if (fieldKey === "eng3") {
          if (!normEng3Fold) normEng3Fold = data.cards.map((cs) => cs.map((c) => normalizeFold(c[3])));
          return normEng3Fold;
        }
        if (!normEng4Fold) normEng4Fold = data.cards.map((cs) => cs.map((c) => normalizeFold(c[4])));
        return normEng4Fold;
      }

      function findMatchesInNorm(normStr, normQ, wholeWord) {
        const hits = [];
        let pos = 0;
        while ((pos = normStr.indexOf(normQ, pos)) !== -1) {
          const end = pos + normQ.length;
          if (wholeWord) {
            const leftOk = pos === 0 || !WORD_CHAR_RE.test(normStr[pos - 1]);
            const rightOk = end === normStr.length || !WORD_CHAR_RE.test(normStr[end]);
            if (!leftOk || !rightOk) { pos += 1; continue; }
          }
          hits.push([pos, end]);
          pos = end;
        }
        return hits;
      }

      function findLemmaMatchesInNorm(normStr, formSet) {
        const hits = [];
        const len = normStr.length;
        let i = 0;
        while (i < len) {
          if (!WORD_CHAR_RE.test(normStr[i])) { i++; continue; }
          let j = i + 1;
          while (j < len && WORD_CHAR_RE.test(normStr[j])) j++;
          if (formSet.has(normStr.slice(i, j))) hits.push([i, j]);
          i = j;
        }
        return hits;
      }

      function buildHighlightedSnippet(rawText, normQ, isExact, wholeWord, formSet = null) {
        const { src, norm, map } = buildNormWithMap(rawText, isExact);
        const normHits = formSet
          ? findLemmaMatchesInNorm(norm, formSet)
          : findMatchesInNorm(norm, normQ, wholeWord);
        if (!normHits.length) return escHtml(src.length > 180 ? src.slice(0, 180) + "…" : src);

        const origRanges = normHits.map(([ns, ne]) => {
          const s = map[ns];
          let e = map[ne - 1] + 1;
          while (e < src.length && src.charCodeAt(e) >= 0x0300 && src.charCodeAt(e) <= 0x036F) e++;
          return [s, e];
        });

        const firstStart = origRanges[0][0];
        const firstEnd = origRanges[0][1];
        let winStart = Math.max(0, firstStart - 64);
        let winEnd = Math.min(src.length, firstEnd + 110);
        if (winStart > 0) {
          const sp = src.indexOf(" ", winStart);
          if (sp !== -1 && sp < firstStart - 8) winStart = sp + 1;
        }
        if (winEnd < src.length) {
          const sp = src.lastIndexOf(" ", winEnd);
          if (sp > firstEnd + 10) winEnd = sp;
        }

        let htmlOut = winStart > 0 ? "…" : "";
        let cursor = winStart;
        for (const [s, e] of origRanges) {
          if (e <= winStart) continue;
          if (s >= winEnd) break;
          const hs = Math.max(s, winStart);
          const he = Math.min(e, winEnd);
          if (hs > cursor) htmlOut += escHtml(src.slice(cursor, hs));
          htmlOut += "<mark>" + escHtml(src.slice(hs, he)) + "</mark>";
          cursor = he;
        }
        if (cursor < winEnd) htmlOut += escHtml(src.slice(cursor, winEnd));
        if (winEnd < src.length) htmlOut += "…";
        return htmlOut;
      }

      /* 권·행번호 직접 이동 파서 (예: Il. 1.1, Od. 9.366, Iliad 6, 1.250) */
      function parseReferenceJumps(rawQ, docs) {
        const m = rawQ.trim().match(/^(?:(?:hom\.?\s*)?(il(?:iad)?|od(?:yssey)?)\.?\s*)?(\d{1,2})(?:[\s.:]+(\d{1,4}))?$/i);
        if (!m) return [];
        const workTok = (m[1] || "").toLowerCase();
        const bookNum = parseInt(m[2], 10);
        const lineNum = m[3] ? parseInt(m[3], 10) : null;
        if (bookNum < 1 || bookNum > 24) return [];

        const targetWorks = workTok.startsWith("il")
          ? ["iliad"]
          : (workTok.startsWith("od") ? ["odyssey"] : ["iliad", "odyssey"]);

        const jumps = [];
        for (const w of targetWorks) {
          const doc = docs.find((d) => d.work === w && d.book === bookNum);
          if (!doc) continue;
          if (lineNum && lineNum > doc.lines) continue;
          const href = doc.href + (lineNum ? ("#l-" + lineNum) : "");
          const label = `${doc.en} · Book ${bookNum}` + (lineNum ? `, Line ${lineNum}` : "");
          jumps.push({ href, label });
        }
        return jumps;
      }

      function renderRefJumps(jumps) {
        if (!refJumpStrip) return;
        if (!jumps.length) {
          refJumpStrip.classList.remove("visible");
          refJumpStrip.innerHTML = "";
          return;
        }
        refJumpStrip.innerHTML =
          '<span class="ref-jump-label">Direct Jump:</span>' +
          jumps.map((j) => `<a class="ref-jump-chip" href="${escHtml(j.href)}">${escHtml(j.label)} →</a>`).join("");
        refJumpStrip.classList.add("visible");
      }

      function renderLemmaChips() {
        if (!lemmaMatchesStrip) return;
        if (searchMode !== "lemma" || currentIsEnglishQuery || !activeLemmaGroups.length) {
          lemmaMatchesStrip.classList.remove("visible");
          lemmaMatchesStrip.innerHTML = "";
          return;
        }
        const chips = [];
        if (activeLemmaGroups.length > 1) {
          chips.push(
            `<button type="button" class="lemma-chip-btn${selectedLemmaIdx === -1 ? " active" : ""}" data-lemma-idx="-1">All lemmas (${activeLemmaGroups.length})</button>`
          );
        }
        activeLemmaGroups.forEach((g, idx) => {
          const act = (activeLemmaGroups.length === 1 || selectedLemmaIdx === idx) ? " active" : "";
          const posTxt = g.pos ? ` (${escHtml(g.pos)})` : "";
          chips.push(
            `<button type="button" class="lemma-chip-btn${act}" data-lemma-idx="${idx}">` +
              `<span class="chip-grc" lang="grc">${escHtml(g.headword)}</span>` +
              `<span class="chip-meta">${posTxt} · ${g.forms.length} forms</span>` +
            `</button>`
          );
        });
        lemmaMatchesStrip.innerHTML = '<span class="lemma-matches-label">Lemma:</span>' + chips.join("");
        lemmaMatchesStrip.classList.add("visible");
      }

      function syncUrlQuery(q) {
        try {
          const url = new URL(window.location.href);
          if (q) { url.searchParams.set("q", q); url.searchParams.set("mode", searchMode); }
          else { url.searchParams.delete("q"); url.searchParams.delete("mode"); }
          window.history.replaceState(null, "", url.pathname + url.search + url.hash);
        } catch (_) {}
      }

      function showCatalogueView() {
        searchPanel.classList.remove("active");
        catalogue.classList.remove("hidden");
        lemmaMatchesStrip.classList.remove("visible");
        refJumpStrip.classList.remove("visible");
        syncUrlQuery("");
        updateStickyState();
      }

      function getFilteredGroups(data) {
        const val = searchWorkFilter ? searchWorkFilter.value : "all";
        if (val === "all") return lastMatches;
        if (val === "work:iliad") return lastMatches.filter((g) => data.docs[g.docIdx].work === "iliad");
        if (val === "work:odyssey") return lastMatches.filter((g) => data.docs[g.docIdx].work === "odyssey");
        return lastMatches.filter((g) => String(g.docIdx) === val);
      }

      function populateWorkFilter(data) {
        if (!searchWorkFilter) return;
        const prev = searchWorkFilter.value;
        let totalHitsAll = 0;
        let ilHits = 0, odHits = 0;
        for (const g of lastMatches) {
          totalHitsAll += g.occCount;
          if (data.docs[g.docIdx].work === "iliad") ilHits += g.occCount;
          else odHits += g.occCount;
        }
        const opts = [`<option value="all">All Books (${lastMatches.length} books · ${totalHitsAll} hits)</option>`];
        const workOpts = [];
        if (ilHits > 0) workOpts.push(`<option value="work:iliad">Iliad (${ilHits} hits)</option>`);
        if (odHits > 0) workOpts.push(`<option value="work:odyssey">Odyssey (${odHits} hits)</option>`);
        if (workOpts.length) opts.push(`<optgroup label="By Epic">${workOpts.join("")}</optgroup>`);

        const bookOpts = lastMatches.map((g) => {
          const d = data.docs[g.docIdx];
          return `<option value="${g.docIdx}">${escHtml(d.en)} · Book ${d.book} (${g.occCount})</option>`;
        });
        if (bookOpts.length) opts.push(`<optgroup label="By Book">${bookOpts.join("")}</optgroup>`);

        searchWorkFilter.innerHTML = opts.join("");
        const valid = new Set(["all", "work:iliad", "work:odyssey", ...lastMatches.map((g) => String(g.docIdx))]);
        searchWorkFilter.value = valid.has(prev) ? prev : "all";
      }

      function renderSearchResults(data) {
        const useLemmaSet = !currentIsEnglishQuery && searchMode === "lemma" && activeLemmaFormSet && activeLemmaFormSet.size > 0;
        const isExact = (useLemmaSet || currentIsEnglishQuery) ? false : isExactOpt;
        const wholeWord = useLemmaSet ? false : isWordOpt;
        const normQ = (isExact ? normalizeExact(lastQueryRaw) : normalizeFold(lastQueryRaw)).trim();

        const filteredGroups = getFilteredGroups(data);
        let totalBooks = filteredGroups.length;
        let totalHits = 0;
        let totalCards = 0;
        for (const g of filteredGroups) {
          totalCards += g.hits.length;
          totalHits += g.occCount;
        }

        const lemmaNoteHtml = useLemmaSet
          ? (activeLemmaGroups.length === 1 || (selectedLemmaIdx >= 0 && activeLemmaGroups[selectedLemmaIdx])
              ? `<span class="status-lemma-note">(<span class="status-lemma-grc" lang="grc">${escHtml((activeLemmaGroups[selectedLemmaIdx] || activeLemmaGroups[0]).headword)}</span>)</span>`
              : `<span class="status-lemma-note">(${activeLemmaGroups.length} lemmas)</span>`)
          : (currentIsEnglishQuery
              ? `<span class="status-lemma-note">(English)</span>`
              : (lemmaFallbackNotice ? `<span class="status-lemma-note">(${escHtml(lemmaFallbackNotice)})</span>` : ""));

        const headHtml =
          `<span class="status-prefix">Results for</span>` +
          `<span class="status-query" lang="${currentIsEnglishQuery ? "en" : "grc"}">${escHtml(lastQueryRaw)}</span>` +
          lemmaNoteHtml + `<span class="status-sep">—</span>`;

        if (!filteredGroups.length) {
          const hasJump = refJumpStrip && refJumpStrip.classList.contains("visible");
          searchStatus.innerHTML = headHtml + `<span class="status-empty">${hasJump ? "Direct jump available above" : "No matching passages"}</span>`;
          searchResults.innerHTML = hasJump ? "" : '<div class="search-notice">No matching passages found.</div>';
          return;
        }

        searchStatus.innerHTML =
          headHtml +
          `<span class="status-stats">` +
            totalBooks + (totalBooks === 1 ? " book" : " books") +
            `<span class="status-sep">·</span>` +
            totalHits + (totalHits === 1 ? " hit" : " hits") +
          `</span>`;

        let renderedCount = 0;
        const parts = [];

        for (const g of filteredGroups) {
          if (renderedCount >= shownLimit) break;
          const doc = data.docs[g.docIdx];
          const slice = g.hits.slice(0, shownLimit - renderedCount);
          renderedCount += slice.length;

          const itemsHtml = slice.map((hit) => {
            const c = data.cards[g.docIdx][hit.cardIdx];
            const startL = c[0], endL = c[1];
            const cardId = c[5] || String(startL);
            const rangeLbl = startL === endL ? String(startL) : `${startL}–${endL}`;

            const qParams = new URLSearchParams();
            qParams.set("q", lastQueryRaw);
            if (hit.src === "murray") {
              qParams.set("view", "murray");
              qParams.set("mode", "exact");
            } else if (hit.src === "butler") {
              qParams.set("view", "butler");
              qParams.set("mode", "exact");
            } else if (useLemmaSet) {
              qParams.set("mode", "lemma");
              if (activeLemmaGroups.length === 1) qParams.set("lemma", activeLemmaGroups[0].headword);
              else if (selectedLemmaIdx >= 0 && activeLemmaGroups[selectedLemmaIdx]) qParams.set("lemma", activeLemmaGroups[selectedLemmaIdx].headword);
            } else {
              qParams.set("mode", "exact");
            }
            if (isExact) qParams.set("exact", "1");
            if (wholeWord && !useLemmaSet) qParams.set("word", "1");

            const href = `${doc.href}?${qParams.toString()}#card-${encodeURIComponent(cardId)}`;
            const rawText = hit.src === "murray" ? c[3] : (hit.src === "butler" ? c[4] : c[2]);
            const snippetHtml = buildHighlightedSnippet(rawText, normQ, isExact, wholeWord, useLemmaSet ? activeLemmaFormSet : null);

            const transTag = hit.src === "murray"
              ? '<span class="hit-trans-tag">A. T. Murray</span>'
              : (hit.src === "butler" ? '<span class="hit-trans-tag">Samuel Butler</span>' : "");

            return (
              `<li><a class="hit-link" href="${escHtml(href)}">` +
                `<span class="hit-badges"><span class="hit-sec">ll. ${escHtml(rangeLbl)}</span>${transTag}</span>` +
                `<span class="hit-snippet" lang="${hit.src === "grc" ? "grc" : "en"}">${snippetHtml}</span>` +
              `</a></li>`
            );
          }).join("");

          parts.push(
            `<div class="search-doc-group">` +
              `<div class="search-doc-head">` +
                `<a class="search-doc-title" href="${escHtml(doc.href)}">` +
                  `<span class="doc-en">${escHtml(doc.en)} · Book ${doc.book}</span>` +
                  `<span class="doc-grc" lang="grc">${escHtml(doc.grc)}</span>` +
                `</a>` +
                `<span class="search-doc-count">${g.occCount} ${g.occCount === 1 ? "hit" : "hits"}</span>` +
              `</div>` +
              `<ul class="hit-list">${itemsHtml}</ul>` +
            `</div>`
          );
        }

        if (renderedCount < totalCards) {
          const nextStep = Math.min(PAGE_SIZE, totalCards - renderedCount);
          parts.push(
            `<div class="load-more-wrap">` +
              `<button type="button" class="load-more-btn" id="loadMoreBtn">Load more (+${nextStep} / ${totalCards - renderedCount} remaining)</button>` +
            `</div>`
          );
        }

        searchResults.innerHTML = parts.join("");
        const moreBtn = document.getElementById("loadMoreBtn");
        if (moreBtn) {
          moreBtn.addEventListener("click", () => { shownLimit += PAGE_SIZE; renderSearchResults(data); });
        }
      }

      function computeMatchesAndRender(data) {
        const useLemmaSet = !currentIsEnglishQuery && searchMode === "lemma" && activeLemmaGroups.length > 0;
        const isExact = (useLemmaSet || currentIsEnglishQuery) ? false : isExactOpt;
        const wholeWord = useLemmaSet ? false : isWordOpt;
        const normQ = (isExact ? normalizeExact(lastQueryRaw) : normalizeFold(lastQueryRaw)).trim();

        activeLemmaFormSet = useLemmaSet ? buildActiveLemmaFormSet(activeLemmaGroups, selectedLemmaIdx) : null;
        const transScope = searchTransFilter ? searchTransFilter.value : "both";
        const groups = [];

        if (currentIsEnglishQuery) {
          const eng3Cache = (transScope === "both" || transScope === "murray") ? getNormCache(data, "eng3") : null;
          const eng4Cache = (transScope === "both" || transScope === "butler") ? getNormCache(data, "eng4") : null;

          for (let d = 0; d < data.docs.length; d++) {
            const cCount = data.cards[d].length;
            const docHits = [];
            let docOccs = 0;
            for (let c = 0; c < cCount; c++) {
              if (eng3Cache) {
                const occs = findMatchesInNorm(eng3Cache[d][c], normQ, wholeWord);
                if (occs.length) { docHits.push({ cardIdx: c, count: occs.length, src: "murray" }); docOccs += occs.length; }
              }
              if (eng4Cache) {
                const occs = findMatchesInNorm(eng4Cache[d][c], normQ, wholeWord);
                if (occs.length) { docHits.push({ cardIdx: c, count: occs.length, src: "butler" }); docOccs += occs.length; }
              }
            }
            if (docHits.length) groups.push({ docIdx: d, hits: docHits, occCount: docOccs });
          }
        } else {
          const grcCache = getNormCache(data, isExact ? "grc-exact" : "grc-fold");
          for (let d = 0; d < data.docs.length; d++) {
            const normCards = grcCache[d];
            const docHits = [];
            let docOccs = 0;
            for (let c = 0; c < normCards.length; c++) {
              const occs = activeLemmaFormSet
                ? findLemmaMatchesInNorm(normCards[c], activeLemmaFormSet)
                : findMatchesInNorm(normCards[c], normQ, wholeWord);
              if (occs.length) {
                docHits.push({ cardIdx: c, count: occs.length, src: "grc" });
                docOccs += occs.length;
              }
            }
            if (docHits.length) groups.push({ docIdx: d, hits: docHits, occCount: docOccs });
          }
        }

        lastMatches = groups;
        shownLimit = PAGE_SIZE;
        populateWorkFilter(data);
        renderSearchResults(data);
        updateStickyState();
      }

      async function runSearch() {
        const rawQ = input.value.trim();
        lastQueryRaw = rawQ;
        activeLemmaGroups = [];
        selectedLemmaIdx = -1;
        activeLemmaFormSet = null;
        lemmaFallbackNotice = "";

        if (!rawQ) { showCatalogueView(); return; }

        currentIsEnglishQuery = /[A-Za-z]/.test(rawQ) && !GREEK_LETTER_RE.test(rawQ);
        syncFilterControlsVisibility();
        syncUrlQuery(rawQ);
        catalogue.classList.add("hidden");
        searchPanel.classList.add("active");
        lemmaMatchesStrip.classList.remove("visible");

        if (indexState !== "ready") {
          searchStatus.textContent = "Loading corpus search index...";
          searchResults.innerHTML = "";
        }

        let data;
        try {
          data = await ensureIndex();
        } catch (_) {
          searchStatus.textContent = "search_index.js could not be loaded.";
          searchResults.innerHTML = '<div class="search-notice">search_index.js 파일을 찾을 수 없습니다.</div>';
          return;
        }

        if (input.value.trim() !== rawQ) return;

        const jumps = parseReferenceJumps(rawQ, data.docs);
        renderRefJumps(jumps);

        if (jumps.length > 0 && /^(?:(?:hom\.?\s*)?(?:il(?:iad)?|od(?:yssey)?)\.?\s*)?\d{1,2}(?:[\s.:]+\d{1,4})?$/i.test(rawQ)) {
          lastMatches = [];
          populateWorkFilter(data);
          searchStatus.innerHTML =
            `<span class="status-prefix">Reference</span>` +
            `<span class="status-query">${escHtml(rawQ)}</span>` +
            `<span class="status-sep">—</span>` +
            `<span class="status-stats">${jumps.length} ${jumps.length === 1 ? "match" : "matches"}</span>`;
          searchResults.innerHTML = "";
          updateStickyState();
          return;
        }

        const normQ = (isExactOpt && !currentIsEnglishQuery && searchMode !== "lemma"
          ? normalizeExact(rawQ)
          : normalizeFold(rawQ)).trim();

        if (normQ.length < 2) {
          searchStatus.textContent = "Enter at least 2 characters to search all 48 books.";
          searchResults.innerHTML = "";
          return;
        }

        if (!currentIsEnglishQuery && searchMode === "lemma" && GREEK_LETTER_RE.test(rawQ)) {
          searchStatus.innerHTML =
            `<span class="status-prefix">Results for</span><span class="status-query" lang="grc">${escHtml(rawQ)}</span>` +
            `<span class="status-sep">—</span><span class="status-empty">Resolving lemma &amp; forms...</span>`;
          searchResults.innerHTML = "";
          try {
            const groups = await resolveLemmaGroups(rawQ);
            if (input.value.trim() !== rawQ) return;
            if (groups.length > 0) {
              activeLemmaGroups = groups;
              selectedLemmaIdx = -1;
              renderLemmaChips();
            } else {
              lemmaFallbackNotice = "exact match";
            }
          } catch (err) {
            if ((err && err.name === "AbortError") || input.value.trim() !== rawQ) return;
            lemmaFallbackNotice = "exact match";
          }
        }

        computeMatchesAndRender(data);
      }

      if (lemmaMatchesStrip) {
        lemmaMatchesStrip.addEventListener("click", (e) => {
          const btn = e.target.closest(".lemma-chip-btn");
          if (!btn || !window.HOMER_SEARCH_INDEX) return;
          const idx = parseInt(btn.getAttribute("data-lemma-idx"), 10);
          if (!Number.isNaN(idx)) {
            selectedLemmaIdx = idx;
            renderLemmaChips();
            computeMatchesAndRender(window.HOMER_SEARCH_INDEX);
          }
        });
      }
      if (searchModeSeg) {
        searchModeSeg.addEventListener("click", (e) => {
          const btn = e.target.closest(".seg-btn");
          if (btn && !btn.disabled) setSearchMode(btn.getAttribute("data-mode"), true);
          input.focus();
        });
      }
      input.addEventListener("focus", () => { if (indexState === "idle") ensureIndex().catch(() => {}); });

      function applyGreekTransform() {
        if (!greekInputEnabled || isComposing || !input.value) return;
        const val = input.value;
        const s0 = typeof input.selectionStart === "number" ? input.selectionStart : val.length;
        const e0 = typeof input.selectionEnd === "number" ? input.selectionEnd : val.length;
        const conv = convertBetaInputWithSelection(val, s0, e0);
        if (conv.text !== val) {
          input.value = conv.text;
          try { input.setSelectionRange(conv.start, conv.end); } catch (_) {}
        }
      }

      input.addEventListener("compositionstart", () => { isComposing = true; });
      input.addEventListener("compositionend", () => {
        isComposing = false; applyGreekTransform();
        clearTimeout(debounceTimer);
        if (!input.value.trim()) { showCatalogueView(); return; }
        debounceTimer = setTimeout(runSearch, 180);
      });
      input.addEventListener("input", () => {
        applyGreekTransform();
        clearTimeout(debounceTimer);
        if (!input.value.trim()) { showCatalogueView(); return; }
        debounceTimer = setTimeout(runSearch, 180);
      });
      greekModeBtn.addEventListener("click", () => { setGreekMode(!greekInputEnabled); input.focus(); });
      if (searchForm) searchForm.addEventListener("submit", (e) => { e.preventDefault(); clearTimeout(debounceTimer); runSearch(); });
      input.addEventListener("keydown", (e) => { if (e.key === "Escape") { input.value = ""; showCatalogueView(); } });

      optExact.addEventListener("click", () => {
        isExactOpt = !isExactOpt;
        optExact.classList.toggle("active", isExactOpt);
        optExact.setAttribute("aria-pressed", isExactOpt ? "true" : "false");
        if (searchMode !== "lemma" && !currentIsEnglishQuery && window.HOMER_SEARCH_INDEX) computeMatchesAndRender(window.HOMER_SEARCH_INDEX);
      });
      optWord.addEventListener("click", () => {
        isWordOpt = !isWordOpt;
        optWord.classList.toggle("active", isWordOpt);
        optWord.setAttribute("aria-pressed", isWordOpt ? "true" : "false");
        if ((searchMode !== "lemma" || currentIsEnglishQuery) && window.HOMER_SEARCH_INDEX) computeMatchesAndRender(window.HOMER_SEARCH_INDEX);
      });
      if (searchTransFilter) searchTransFilter.addEventListener("change", () => {
        if (window.HOMER_SEARCH_INDEX && currentIsEnglishQuery) computeMatchesAndRender(window.HOMER_SEARCH_INDEX);
      });
      if (searchWorkFilter) searchWorkFilter.addEventListener("change", () => {
        shownLimit = PAGE_SIZE;
        if (window.HOMER_SEARCH_INDEX) renderSearchResults(window.HOMER_SEARCH_INDEX);
      });

      function goHome() {
        clearTimeout(debounceTimer);
        input.value = "";
        showCatalogueView();
        window.scrollTo({ top: 0, behavior: "smooth" });
      }
      if (brandHome) {
        brandHome.addEventListener("click", goHome);
        brandHome.addEventListener("keydown", (e) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); goHome(); } });
      }
      clearSearchBtn.addEventListener("click", () => { input.value = ""; showCatalogueView(); input.focus(); });

      document.addEventListener("keydown", (e) => {
        if (e.key === "/" && document.activeElement !== input && !/INPUT|TEXTAREA|SELECT/.test(document.activeElement.tagName)) {
          e.preventDefault();
          input.focus();
        }
      });

      syncFilterControlsVisibility();
      const initParams = new URLSearchParams(window.location.search);
      const initQ = (initParams.get("q") || "").trim();
      const initMode = initParams.get("mode");
      if (initQ) {
        if (/[A-Za-z]/.test(initQ) && !GREEK_LETTER_RE.test(initQ)) setGreekMode(false);
        else if (initMode === "exact") setSearchMode("exact", false);
        input.value = initQ;
        runSearch();
      }
    })();
  </script>
  <script data-goatcounter="https://classicaholic.synology.me/count"
          async src="//classicaholic.synology.me/count.js"></script>
</body>
</html>
"""


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Homer's Epics HTML 폴더를 스캔하여 index.html과 search_index.js를 생성합니다."
    )
    parser.add_argument(
        "html_dir",
        type=Path,
        help="iliad_01.html~odyssey_24.html 파일이 들어 있는 출력 폴더 경로",
    )
    args = parser.parse_args()

    if not args.html_dir.is_dir():
        raise SystemExit(f"폴더를 찾을 수 없습니다: {args.html_dir}")

    books_by_slug, index_docs, index_cards = scan_books(args.html_dir)
    if not index_docs:
        raise SystemExit(f"iliad_XX.html 또는 odyssey_XX.html 파일을 찾지 못했습니다: {args.html_dir}")

    index_path = args.html_dir / "index.html"
    index_path.write_text(build_index_html(books_by_slug), encoding="utf-8")

    search_js_path = args.html_dir / "search_index.js"
    search_js = build_search_index_js(index_docs, index_cards)
    search_js_path.write_text(search_js, encoding="utf-8")

    size_mb = search_js_path.stat().st_size / (1024 * 1024)
    total_cards = sum(len(c) for c in index_cards)
    print(
        f"[OK] index.html 생성 완료 "
        f"(Iliad {len(books_by_slug['iliad'])}권 / Odyssey {len(books_by_slug['odyssey'])}권)"
    )
    print(f"[OK] search_index.js 생성 완료 ({size_mb:.2f} MB, {total_cards:,}개 card 블록)")


if __name__ == "__main__":
    main()