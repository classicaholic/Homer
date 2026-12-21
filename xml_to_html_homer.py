#!/usr/bin/env python3
"""
Homer's Epics TEI P5 XML -> 인터랙티브 대역 HTML 변환기 (v6)
- 입력 폴더에서 tlg0012.tlg001 / tlg002의 grc2, eng3(A. T. Murray), eng4(Samuel Butler) 자동 인식
- 일리아스 24권(iliad_01.html~iliad_24.html), 오디세이아 24권(odyssey_01.html~odyssey_24.html) 생성
- Samuel Butler(eng4) 스트림 기반 정렬 엔진:
  * LIS 기반 오타 마일스톤 자동 필터링
  * 그리스어 card 경계에 맞춰 문단/문장 단위로 깔끔하게 분할(태그 밸런스 자동 유지)
- 넓은 화면 6보격 그리스어 원문 줄바꿈 방지(--grc-col-w 자동 측정) + 잔여 폭 번역본 배분
- 표준 라이브러리만 사용
"""

import argparse
import html
import re
import xml.etree.ElementTree as ET
from bisect import bisect_right
from dataclasses import dataclass, field
from datetime import date
from pathlib import Path

# ----------------------------------------------------------------------
# 사이트 공통 메타데이터 & Perseus 출처 설정
# ----------------------------------------------------------------------
SITE_TITLE = "Homer’s Epics"
SITE_SUBTITLE_PREFIX = "TLG 0012 · Ὁμήρου Ἔπη"
EDITION_PUBLISHER = "ALEXANDREIA Press"
EDITION_SINCE = "2026"
PERSEUS_SITE_URL = "https://www.perseus.tufts.edu/"
PERSEUS_REPO_BASE = "https://github.com/PerseusDL/canonical-greekLit"
PERSEUS_COMMIT_SHA = "8eaad8b8140c96ff6dbbb3aa750af81b88e46807"
PERSEUS_TLG_DIR = "data/tlg0012"
DEPLOY_URL = "https://www.alexandreia.info/Homer/"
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

WORKS_META: dict[str, dict[str, str]] = {
    "tlg001": {
        "slug": "iliad",
        "en_title": "Iliad",
        "grc_title": "Ἰλιάς",
        "grc_genitive": "Ἰλιάδος",
        "ko_title": "일리아스",
        "grc_file": "tlg0012.tlg001.perseus-grc2.xml",
        "eng3_file": "tlg0012.tlg001.perseus-eng3.xml",
        "eng4_file": "tlg0012.tlg001.perseus-eng4.xml",
        "grc_editor": "D. B. Monro & T. W. Allen",
        "grc_col_title": "Greek Original (ed. D. B. Monro & T. W. Allen)",
        "grc_col_sub": "Clarendon Press, 1908–1920",
        "eng3_col_title": "A. T. Murray",
        "eng3_col_sub": "Loeb Classical Library, 1924–1925",
        "eng4_col_title": "Samuel Butler",
        "eng4_col_sub": "Longmans, Green, and Co., 1898",
    },
    "tlg002": {
        "slug": "odyssey",
        "en_title": "Odyssey",
        "grc_title": "Ὀδύσσεια",
        "grc_genitive": "Ὀδυσσείας",
        "ko_title": "오디세이아",
        "grc_file": "tlg0012.tlg002.perseus-grc2.xml",
        "eng3_file": "tlg0012.tlg002.perseus-eng3.xml",
        "eng4_file": "tlg0012.tlg002.perseus-eng4.xml",
        "grc_editor": "A. T. Murray",
        "grc_col_title": "Greek Original (ed. A. T. Murray)",
        "grc_col_sub": "Loeb Classical Library, 1919",
        "eng3_col_title": "A. T. Murray",
        "eng3_col_sub": "Loeb Classical Library, 1919",
        "eng4_col_title": "Samuel Butler",
        "eng4_col_sub": "Longmans, Green, and Co., 1900",
    },
}

# eng4(Butler 개정판)에서 <term> 태그가 누락된 대괄호 로마자 그리스어 용어도 동일하게 스타일링
PLAIN_GREEK_GLOSS_RE = re.compile(
    r"\[("
    r"ponos|therapontes?|therap[oô]n|kleos|nemesis|noon|noos|m[eê]nis|"
    r"psukh[eê]|psukhai|nostos|tim[eê]|akhos|at[eê]|d[eê]mos|kosmos|aid[oô]s|"
    r"s[eê]ma(?:ta)?|bi[eê]|daim[oô]n(?:es)?|kharis|kharites|athlos|athloi|"
    r"h[oô]ra[i]?|penthos|aret[eê]|dik[eê]|dikaios|dikaioi|olbos|mantis|"
    r"themis(?:tes)?|al[eê]the(?:ia|a|s)|kr[iî]n[oô]|khoros|pontos|hubris|"
    r"aitios|aitioi|aitia|kerdos|menos|aristos|neikos|euphrosun[eê]"
    r")\]",
    flags=re.IGNORECASE,
)


# ----------------------------------------------------------------------
# 유틸리티 함수
# ----------------------------------------------------------------------
def local_name(tag: str) -> str:
    if not isinstance(tag, str):
        return ""
    return tag.split("}", 1)[-1]


def clean_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text or "").strip()


def full_text(elem: ET.Element | None) -> str:
    if elem is None:
        return ""
    return clean_ws("".join(elem.itertext()))


def esc(text: str) -> str:
    return html.escape(text or "", quote=True)


def format_attrs(elem: ET.Element, exclude: set[str] | None = None) -> str:
    exclude = exclude or set()
    items = []
    for k, v in elem.attrib.items():
        key = local_name(k)
        if key in exclude or not v.strip():
            continue
        items.append(f"{key}={v.strip()}")
    return ", ".join(items)


def extract_person_or_org_names(elem: ET.Element) -> str:
    name_tags = {"persName", "name", "orgName"}
    direct = [full_text(c) for c in elem if local_name(c.tag) in name_tags and full_text(c)]
    if direct:
        return ", ".join(dict.fromkeys(direct))
    return full_text(elem)


def book_filename(slug: str, book_num: int) -> str:
    return f"{slug}_{book_num:02d}.html"


def book_greek_label(work_id: str, book_num: int) -> str:
    """Ἰλιάδος Α–Ω / Ὀδυσσείας α–ω 반환."""
    genitive = WORKS_META[work_id]["grc_genitive"]
    idx = book_num - 1
    if 0 <= idx < len(GREEK_BOOK_LETTERS):
        _, upper_ch, lower_ch = GREEK_BOOK_LETTERS[idx]
        letter = upper_ch if work_id == "tlg001" else lower_ch
        return f"{genitive} {letter}"
    return f"{genitive} {book_num}"


def perseus_blob_url(work_id: str, filename: str) -> str:
    return f"{PERSEUS_REPO_BASE}/blob/{PERSEUS_COMMIT_SHA}/{PERSEUS_TLG_DIR}/{work_id}/{filename}"


def detect_work_id(xml_path: Path) -> str:
    m = re.search(r"tlg0012\.(tlg00[12])\.", xml_path.name)
    if m:
        return m.group(1)
    lower = xml_path.name.lower()
    if "iliad" in lower or "tlg001" in lower:
        return "tlg001"
    if "odyssey" in lower or "tlg002" in lower:
        return "tlg002"
    raise ValueError(f"작품 ID(tlg001/tlg002)를 판별할 수 없습니다: {xml_path.name}")


def parse_line_int(n_val: str, fallback: int | None = None) -> int | None:
    m = re.match(r"(\d+)", (n_val or "").strip())
    return int(m.group(1)) if m else fallback


def tidy_eng_html(raw_html: str) -> str:
    """영문 XML 개행·공백 정리 및 누락된 대괄호 로마자 그리스어 용어 통일 스타일링."""
    s = re.sub(r"[ \t\r\n]+", " ", raw_html or "").strip()
    s = PLAIN_GREEK_GLOSS_RE.sub(
        r"[<span class='eng-term' lang='grc-Latn' data-tip='Transliterated Greek (Samuel Butler rev.)'>\1</span>]",
        s,
    )
    s = re.sub(r" +([,.;:?!\]\)”’])", r"\1", s)
    s = re.sub(r"([\[\(“‘]) +", r"\1", s)
    s = re.sub(r"(<span class='eng-quote'>) +", r"\1", s)
    s = re.sub(r" +(</span>)", r"\1", s)
    s = re.sub(r"(<span class='eng-line-no'[^>]*>\d+</span>) +", r"\1", s)
    return s.strip()


# ----------------------------------------------------------------------
# 데이터 모델
# ----------------------------------------------------------------------
@dataclass
class LineItem:
    n: str
    line_num: int
    html_text: str
    plain_text: str
    is_para: bool = False
    q_depth: int = 0
    card_n: str = "1"


@dataclass
class CardBlock:
    card_n: str
    start_line: int
    end_line: int
    lines: list[LineItem] = field(default_factory=list)
    eng3_html: str = ""
    eng4_html: str = ""


# ----------------------------------------------------------------------
# 스트림 기반 영문 권(Book) 정렬기 (Butler eng4 및 비일치 권용)
# ----------------------------------------------------------------------
class StreamEnglishBook:
    """권 전체 영문 텍스트를 인라인 이벤트 스트림으로 평탄화한 뒤,
    LIS 오타 필터링 + 선형 보간 + 문단/문장 경계 분할로 그리스어 card에 정렬."""

    def __init__(self, book_div: ET.Element):
        self.events: list[tuple[object, ...]] = []
        self._build_events(book_div)

    def _emit_text(self, txt: str, splittable: bool = True) -> None:
        if not txt:
            return
        norm = re.sub(r"\s+", " ", txt)
        if not norm:
            return
        if not splittable:
            self.events.append(("ATOMIC", esc(norm), len(norm)))
            return
        for part in re.split(r"( +)", norm):
            if part:
                self.events.append(("TEXT", part, len(part)))

    def _render_atomic(self, elem: ET.Element) -> str:
        parts: list[str] = []
        if elem.text:
            parts.append(esc(elem.text))
        for ch in elem:
            ctag = local_name(ch.tag)
            if ctag == "milestone":
                unit = ch.attrib.get("unit", "").strip().lower()
                n_val = ch.attrib.get("n", "").strip()
                if unit == "line" and n_val:
                    parts.append(
                        f" <span class='eng-line-no' data-line='{esc(n_val)}' "
                        f"data-tip='Line {esc(n_val)}' aria-hidden='true'>{esc(n_val)}</span> "
                    )
            elif ctag == "note":
                txt = full_text(ch)
                if txt and not re.fullmatch(r"\d+(?:\.\d+)?", txt):
                    parts.append(f" <span class='eng-note' data-tip='{esc(txt)}'>[note]</span> ")
            else:
                parts.append(self._render_atomic(ch))
            if ch.tail:
                parts.append(esc(ch.tail))
        return "".join(parts)

    def _walk_inline(self, elem: ET.Element, q_depth: int = 0, splittable: bool = True) -> None:
        if elem.text:
            self._emit_text(elem.text, splittable=splittable)
        for ch in elem:
            ctag = local_name(ch.tag)
            if ctag == "milestone":
                unit = ch.attrib.get("unit", "").strip().lower()
                n_val = ch.attrib.get("n", "").strip()
                ln = parse_line_int(n_val)
                if unit == "line" and ln is not None:
                    badge = (
                        f" <span class='eng-line-no' data-line='{esc(n_val)}' "
                        f"data-tip='Line {esc(n_val)}' aria-hidden='true'>{esc(n_val)}</span> "
                    )
                    self.events.append(("ANCHOR", ln, "line", badge))
                elif unit == "card" and ln is not None:
                    self.events.append(("ANCHOR", ln, "card", ""))
            elif ctag == "note":
                txt = full_text(ch)
                if txt and not re.fullmatch(r"\d+(?:\.\d+)?", txt):
                    self.events.append(
                        ("ATOMIC", f" <span class='eng-note' data-tip='{esc(txt)}'>[note]</span> ", 0)
                    )
            elif ctag == "quote":
                inner_plain = full_text(ch)
                if inner_plain:
                    has_q = inner_plain.lstrip().startswith(("“", "‘", '"', "'"))
                    lq, rq = ("‘", "’") if q_depth >= 1 else ("“", "”")
                    self.events.append(("OPEN", "<span class='eng-quote'>", "</span>"))
                    if not has_q:
                        self.events.append(("TEXT", lq, 1))
                    self._walk_inline(ch, q_depth + 1, splittable=splittable)
                    if not has_q:
                        self.events.append(("TEXT", rq, 1))
                    self.events.append(("CLOSE",))
            elif ctag == "term":
                inner = tidy_eng_html(self._render_atomic(ch))
                if inner:
                    self.events.append((
                        "ATOMIC",
                        f"<span class='eng-term' lang='grc-Latn' "
                        f"data-tip='Transliterated Greek (Samuel Butler rev.)'>{inner}</span>",
                        len(full_text(ch)),
                    ))
            elif ctag in ("placeName", "persName", "name"):
                raw_txt = "".join(ch.itertext())
                lead_sp = " " if raw_txt and raw_txt[0].isspace() else ""
                trail_sp = " " if raw_txt and raw_txt[-1].isspace() else ""
                inner = tidy_eng_html(self._render_atomic(ch))
                if inner:
                    if lead_sp:
                        self.events.append(("TEXT", " ", 1))
                    self.events.append(("ATOMIC", f"<span class='eng-name'>{inner}</span>", len(full_text(ch))))
                    if trail_sp:
                        self.events.append(("TEXT", " ", 1))
            elif ctag in ("hi", "emph", "foreign"):
                self.events.append(("OPEN", "<em>", "</em>"))
                self._walk_inline(ch, q_depth, splittable=splittable)
                self.events.append(("CLOSE",))
            else:
                self._walk_inline(ch, q_depth, splittable=splittable)

            if ch.tail:
                self._emit_text(ch.tail, splittable=splittable)

    def _build_events(self, node: ET.Element) -> None:
        # <p> 없이 card/book 아래 직접 텍스트가 있는 경우까지 안전 처리
        has_block_children = any(
            local_name(c.tag) in ("div", "p") for c in node
        )
        if not has_block_children and full_text(node):
            self.events.append(("P_START",))
            self._walk_inline(node, q_depth=0, splittable=True)
            self.events.append(("P_END",))
            return

        for ch in node:
            ctag = local_name(ch.tag)
            if ctag == "div" and ch.attrib.get("subtype", "").strip().lower() == "card":
                ln = parse_line_int(ch.attrib.get("n", ""))
                if ln is not None:
                    self.events.append(("ANCHOR", ln, "card", ""))
                self._build_events(ch)
            elif ctag == "milestone":
                unit = ch.attrib.get("unit", "").strip().lower()
                n_val = ch.attrib.get("n", "").strip()
                ln = parse_line_int(n_val)
                if unit == "line" and ln is not None:
                    badge = (
                        f" <span class='eng-line-no' data-line='{esc(n_val)}' "
                        f"data-tip='Line {esc(n_val)}' aria-hidden='true'>{esc(n_val)}</span> "
                    )
                    self.events.append(("ANCHOR", ln, "line", badge))
                elif unit == "card" and ln is not None:
                    self.events.append(("ANCHOR", ln, "card", ""))
            elif ctag == "p":
                if full_text(ch):
                    self.events.append(("P_START",))
                    self._walk_inline(ch, q_depth=0, splittable=True)
                    self.events.append(("P_END",))
            else:
                self._build_events(ch)

    def align_to_cards(self, cards: list[CardBlock]) -> tuple[list[str], int]:
        if not cards:
            return [], 0
        if not self.events:
            return ["" for _ in cards], 0

        max_line = max(c.end_line for c in cards)
        min_line = min(c.start_line for c in cards)

        # 1. 각 이벤트 앞의 누적 글자 위치 계산 및 앵커 수집
        char_pos_before: list[int] = []
        total_chars = 0
        all_line_ms_count = 0
        line_anchors: list[tuple[int, int, int, str]] = []
        card_anchors: list[tuple[int, int, int, str]] = []

        for idx, ev in enumerate(self.events):
            char_pos_before.append(total_chars)
            kind = ev[0]
            if kind in ("TEXT", "ATOMIC"):
                total_chars += int(ev[2])  # type: ignore[arg-type]
            elif kind == "ANCHOR":
                ln = int(ev[1])  # type: ignore[arg-type]
                src_kind = str(ev[2])
                if src_kind == "line":
                    all_line_ms_count += 1
                if min_line <= ln <= max_line + 15:
                    if src_kind == "line":
                        line_anchors.append((idx, total_chars, ln, src_kind))
                    else:
                        card_anchors.append((idx, total_chars, ln, src_kind))

        if total_chars == 0:
            return ["" for _ in cards], 0

        # card 앵커가 단순 연번(1,2,3...)이 아니라 실제 행번호 체계일 때만 보조 앵커로 병합
        card_looks_like_lines = (
            len(card_anchors) >= 2
            and max(a[2] for a in card_anchors) >= max_line * 0.4
            and max(a[2] for a in card_anchors) > len(card_anchors) * 2
        )
        if len(line_anchors) >= 3 and card_looks_like_lines:
            raw_anchors = sorted(line_anchors + card_anchors, key=lambda x: x[0])
        elif len(line_anchors) >= 3:
            raw_anchors = line_anchors
        elif card_looks_like_lines:
            raw_anchors = sorted(line_anchors + card_anchors, key=lambda x: x[0])
        else:
            raw_anchors = line_anchors

        # 2. 인접 중복 앵커 정리 (<= 12자 간격에 같은 행번호면 'line' 우선 유지)
        dedup_anchors: list[tuple[int, int, int, str]] = []
        for anc in raw_anchors:
            if dedup_anchors and anc[2] == dedup_anchors[-1][2] and (anc[1] - dedup_anchors[-1][1]) <= 12:
                if anc[3] == "line" and dedup_anchors[-1][3] != "line":
                    dedup_anchors[-1] = anc
            else:
                dedup_anchors.append(anc)

        # 3. 엄격 증가 LIS + 선형 기대 행번호 오차 최소화(오타 급등/급락/중복 자동 제거)
        n_anc = len(dedup_anchors)
        valid_anchors: list[tuple[int, int, int, str]] = []
        if n_anc > 0:
            dp_len = [1] * n_anc
            dp_err = [0.0] * n_anc
            dp_prev = [-1] * n_anc

            def dev(anc: tuple[int, int, int, str]) -> float:
                exp = min_line + (anc[1] / total_chars) * max(1, max_line - min_line)
                return abs(anc[2] - exp)

            for i in range(n_anc):
                di = dev(dedup_anchors[i])
                dp_err[i] = di
                for j in range(i):
                    if dedup_anchors[j][2] < dedup_anchors[i][2]:
                        cand_len = dp_len[j] + 1
                        cand_err = dp_err[j] + di
                        if cand_len > dp_len[i] or (cand_len == dp_len[i] and cand_err < dp_err[i]):
                            dp_len[i] = cand_len
                            dp_err[i] = cand_err
                            dp_prev[i] = j

            best_i = max(range(n_anc), key=lambda i: (dp_len[i], -dp_err[i]))
            cur = best_i
            while cur != -1:
                valid_anchors.append(dedup_anchors[cur])
                cur = dp_prev[cur]
            valid_anchors.reverse()

        valid_anchor_ev_indices = {a[0] for a in valid_anchors}
        valid_line_ms_count = sum(1 for a in valid_anchors if a[3] == "line")
        dropped_typos = max(0, all_line_ms_count - valid_line_ms_count)

        # 4. 구간별 선형 보간 매듭 생성
        knots_c: list[int] = []
        knots_l: list[float] = []
        if not valid_anchors or valid_anchors[0][1] > 0:
            knots_c.append(0)
            knots_l.append(float(min_line))
        for _, cp, ln, _ in valid_anchors:
            if knots_c and cp == knots_c[-1]:
                knots_l[-1] = float(ln)
            else:
                knots_c.append(cp)
                knots_l.append(float(ln))
        if knots_c[-1] < total_chars:
            knots_c.append(total_chars)
            knots_l.append(float(max_line))

        def interp_line(c: int) -> float:
            if c <= knots_c[0]:
                return knots_l[0]
            if c >= knots_c[-1]:
                return knots_l[-1]
            pos = bisect_right(knots_c, c) - 1
            pos = max(0, min(pos, len(knots_c) - 2))
            c0, c1 = knots_c[pos], knots_c[pos + 1]
            l0, l1 = knots_l[pos], knots_l[pos + 1]
            if c1 == c0:
                return l0
            return l0 + (l1 - l0) * ((c - c0) / (c1 - c0))

        # 5. 분할 후보 지점 수집 (문단 > 문장 끝 > 절 끝 > 마일스톤 > 공백)
        # (ev_idx, interp_line, kind, ms_line_or_none)
        candidates: list[tuple[int, float, str, int | None]] = []
        prev_nonspace_text = ""
        for idx, ev in enumerate(self.events):
            cp = char_pos_before[idx]
            le = interp_line(cp)
            ek = ev[0]
            if ek == "P_START" and idx > 0:
                candidates.append((idx, le, "para", None))
            elif ek == "ANCHOR" and idx in valid_anchor_ev_indices and ev[2] == "line":
                ms_ln = int(ev[1])  # type: ignore[arg-type]
                if re.search(r"[.?!][\"”’\)\]]*$", prev_nonspace_text):
                    candidates.append((idx, le, "sent_ms", ms_ln))
                else:
                    candidates.append((idx, le, "milestone", ms_ln))
            elif ek == "TEXT":
                t = str(ev[1])
                if t.strip() == "":
                    next_le = interp_line(cp + int(ev[2]))  # type: ignore[arg-type]
                    if re.search(r"[.?!][\"”’\)\]]*$", prev_nonspace_text):
                        candidates.append((idx + 1, next_le, "sent", None))
                    elif re.search(r"[;:—][\"”’\)\]]*$", prev_nonspace_text):
                        candidates.append((idx + 1, next_le, "clause", None))
                    else:
                        candidates.append((idx + 1, next_le, "word", None))
                else:
                    prev_nonspace_text = t
            elif ek == "ATOMIC":
                prev_nonspace_text = ""

        BONUS = {"para": -5.2, "sent_ms": -4.4, "sent": -3.8, "clause": -1.6, "milestone": -1.0, "word": 0.0}
        best_by_idx: dict[int, tuple[float, str, int | None]] = {}
        for idx, le, ck, ms_ln in candidates:
            if idx not in best_by_idx or BONUS[ck] < BONUS[best_by_idx[idx][1]]:
                best_by_idx[idx] = (le, ck, ms_ln)
        cand_list = sorted((idx, le, ck, ms_ln) for idx, (le, ck, ms_ln) in best_by_idx.items())

        # 6. 그리스어 card 경계마다 최적 분할 위치 선택 (단조 증가 보장)
        cut_indices: list[int] = [0]
        last_cut = 0
        total_evs = len(self.events)

        for j in range(len(cards) - 1):
            cur_card = cards[j]
            nxt_card = cards[j + 1]
            target_line = (cur_card.end_line + nxt_card.start_line) / 2.0
            lo_line = cur_card.start_line + 1.0
            hi_line = nxt_card.end_line - 1.0

            best_cand: int | None = None
            best_score = float("inf")

            for idx, le, ck, ms_ln in cand_list:
                if idx <= last_cut or idx >= total_evs:
                    continue
                if le < lo_line - 3.0:
                    continue
                if le > hi_line + 3.0:
                    break

                bonus = BONUS[ck]
                # 현재 카드에 속한 행번호 마일스톤(예: ll. 1–20의 '20')을 다음 카드 첫머리로 밀지 않도록 보정
                if ms_ln is not None and ms_ln <= cur_card.end_line:
                    bonus += 2.2
                elif ms_ln is not None and ms_ln == nxt_card.start_line:
                    bonus -= 1.0

                score = abs(le - target_line) + bonus
                if le < lo_line or le > hi_line:
                    score += 6.0

                if score < best_score:
                    best_score = score
                    best_cand = idx

            if best_cand is None:
                best_cand = last_cut
                for idx in range(last_cut + 1, total_evs):
                    if interp_line(char_pos_before[idx]) >= target_line:
                        best_cand = idx
                        break

            cut_indices.append(best_cand)
            last_cut = best_cand

        cut_indices.append(total_evs)

        # 7. 각 카드 구간을 유효한 HTML(<p>, <span class='eng-quote'> 등 밸런스 유지)로 직렬화
        buckets_html: list[str] = []
        in_p = False
        open_tags: list[tuple[str, str]] = []
        pending_badges: list[str] = []

        for card_i in range(len(cards)):
            s_idx = cut_indices[card_i]
            e_idx = cut_indices[card_i + 1]

            paras_out: list[str] = []
            cur_p_parts: list[str] = []
            p_started_in_card = False

            def flush_p() -> None:
                nonlocal cur_p_parts, p_started_in_card
                if cur_p_parts:
                    body = tidy_eng_html("".join(cur_p_parts))
                    plain = re.sub(r"<[^>]+>", "", body).strip()
                    if plain:
                        paras_out.append(f"<p class='eng-p'>{body}</p>")
                cur_p_parts = []
                p_started_in_card = False

            if in_p:
                p_started_in_card = True
                for o_h, _ in open_tags:
                    cur_p_parts.append(o_h)

            for ev_pos in range(s_idx, e_idx):
                ev = self.events[ev_pos]
                ek = ev[0]
                if ek == "P_START":
                    if p_started_in_card:
                        for _, c_h in reversed(open_tags):
                            cur_p_parts.append(c_h)
                        flush_p()
                    in_p = True
                    p_started_in_card = True
                    for o_h, _ in open_tags:
                        cur_p_parts.append(o_h)
                    if pending_badges:
                        cur_p_parts.extend(pending_badges)
                        pending_badges = []
                elif ek == "P_END":
                    for _, c_h in reversed(open_tags):
                        cur_p_parts.append(c_h)
                    flush_p()
                    in_p = False
                elif ek == "OPEN":
                    o_tag, c_tag = str(ev[1]), str(ev[2])
                    open_tags.append((o_tag, c_tag))
                    if in_p:
                        cur_p_parts.append(o_tag)
                elif ek == "CLOSE":
                    if open_tags:
                        _, c_tag = open_tags.pop()
                        if in_p:
                            cur_p_parts.append(c_tag)
                elif ek == "TEXT":
                    t_str = str(ev[1])
                    if not in_p and t_str.strip():
                        in_p = True
                        p_started_in_card = True
                        if pending_badges:
                            cur_p_parts.extend(pending_badges)
                            pending_badges = []
                    if in_p:
                        cur_p_parts.append(esc(t_str))
                elif ek == "ATOMIC":
                    if not in_p:
                        in_p = True
                        p_started_in_card = True
                        if pending_badges:
                            cur_p_parts.extend(pending_badges)
                            pending_badges = []
                    cur_p_parts.append(str(ev[1]))
                elif ek == "ANCHOR":
                    src_kind = str(ev[2])
                    badge = str(ev[3])
                    # LIS를 통과한 정상 행번호 마일스톤만 위첨자 배지로 표시 (오타 배지 노출 방지)
                    if src_kind == "line" and badge and (ev_pos in valid_anchor_ev_indices):
                        if in_p:
                            cur_p_parts.append(badge)
                        else:
                            pending_badges.append(badge)

            if in_p and p_started_in_card:
                for _, c_h in reversed(open_tags):
                    cur_p_parts.append(c_h)
                flush_p()

            buckets_html.append("\n".join(paras_out))

        return buckets_html, dropped_typos


# ----------------------------------------------------------------------
# 영문 번역 XML 파서 (eng3: A. T. Murray, eng4: Samuel Butler)
# ----------------------------------------------------------------------
class HomerEnglishParser:
    """Perseus eng3 / eng4 XML을 권별로 파싱."""

    def __init__(self, xml_path: Path, edition_key: str):
        self.xml_path = xml_path
        self.edition_key = edition_key  # "eng3" | "eng4"
        self.tree = ET.parse(xml_path)
        self.root = self.tree.getroot()
        # book_num -> {"by_card": {card_n: html}, "stream": StreamEnglishBook}
        self.books: dict[int, dict[str, object]] = {}
        self.dropped_typos_total: int = 0
        self._parse_all_books()

    def _render_eng_node(self, elem: ET.Element, q_depth: int = 0) -> str:
        parts: list[str] = []
        if elem.text:
            parts.append(esc(elem.text))

        for ch in elem:
            ctag = local_name(ch.tag)
            if ctag == "milestone":
                unit = ch.attrib.get("unit", "").strip().lower()
                n_val = ch.attrib.get("n", "").strip()
                if unit == "line" and n_val:
                    parts.append(
                        f" <span class='eng-line-no' data-line='{esc(n_val)}' "
                        f"data-tip='Line {esc(n_val)}' aria-hidden='true'>{esc(n_val)}</span> "
                    )
            elif ctag == "note":
                txt = full_text(ch)
                if txt and not re.fullmatch(r"\d+(?:\.\d+)?", txt):
                    parts.append(f" <span class='eng-note' data-tip='{esc(txt)}'>[note]</span> ")
            elif ctag == "quote":
                inner = tidy_eng_html(self._render_eng_node(ch, q_depth + 1))
                if inner:
                    stripped_plain = re.sub(r"<[^>]+>", "", inner).lstrip()
                    has_q = stripped_plain.startswith(("“", "‘", '"', "'"))
                    if has_q:
                        parts.append(f" <span class='eng-quote'>{inner}</span> ")
                    else:
                        lq, rq = ("‘", "’") if q_depth >= 1 else ("“", "”")
                        parts.append(f" <span class='eng-quote'>{lq}{inner}{rq}</span> ")
            elif ctag == "term":
                inner = tidy_eng_html(self._render_eng_node(ch, q_depth))
                if inner:
                    parts.append(
                        f"<span class='eng-term' lang='grc-Latn' "
                        f"data-tip='Transliterated Greek (Samuel Butler rev.)'>{inner}</span>"
                    )
            elif ctag in ("placeName", "persName", "name"):
                raw_txt = "".join(ch.itertext())
                lead_sp = " " if raw_txt and raw_txt[0].isspace() else ""
                trail_sp = " " if raw_txt and raw_txt[-1].isspace() else ""
                inner = tidy_eng_html(self._render_eng_node(ch, q_depth))
                if inner:
                    parts.append(f"{lead_sp}<span class='eng-name'>{inner}</span>{trail_sp}")
            elif ctag in ("hi", "emph", "foreign"):
                inner = tidy_eng_html(self._render_eng_node(ch, q_depth))
                if inner:
                    parts.append(f"<em>{inner}</em>")
            else:
                parts.append(self._render_eng_node(ch, q_depth))

            if ch.tail:
                parts.append(esc(ch.tail))

        return "".join(parts)

    def _parse_all_books(self) -> None:
        body_el = None
        for el in self.root.iter():
            if local_name(el.tag) == "body":
                body_el = el
                break
        if body_el is None:
            return

        for book_div in body_el.iter():
            if (
                local_name(book_div.tag) != "div"
                or book_div.attrib.get("subtype", "").strip().lower() != "book"
            ):
                continue
            bn_str = book_div.attrib.get("n", "").strip()
            if not bn_str.isdigit():
                continue
            book_num = int(bn_str)

            by_card: dict[str, str] = {}
            if self.edition_key == "eng3":
                card_divs = [
                    c for c in book_div
                    if local_name(c.tag) == "div" and c.attrib.get("subtype", "").strip().lower() == "card"
                ]
                for cdiv in card_divs:
                    card_n = cdiv.attrib.get("n", "").strip()
                    if not card_n:
                        continue
                    card_p_htmls: list[str] = []
                    p_els = [c for c in cdiv if local_name(c.tag) == "p"]
                    if not p_els:
                        rendered = tidy_eng_html(self._render_eng_node(cdiv, 0))
                        if rendered:
                            card_p_htmls.append(f"<p class='eng-p'>{rendered}</p>")
                    else:
                        for p_el in p_els:
                            rendered = tidy_eng_html(self._render_eng_node(p_el, 0))
                            if re.sub(r"<[^>]+>", "", rendered).strip():
                                card_p_htmls.append(f"<p class='eng-p'>{rendered}</p>")
                    if card_p_htmls:
                        if card_n in by_card:
                            by_card[card_n] += "\n" + "\n".join(card_p_htmls)
                        else:
                            by_card[card_n] = "\n".join(card_p_htmls)

            stream_book = StreamEnglishBook(book_div)
            self.books[book_num] = {"by_card": by_card, "stream": stream_book}

    def align_to_cards(self, book_num: int, cards: list[CardBlock]) -> list[str]:
        book_data = self.books.get(book_num)
        if not book_data or not cards:
            return ["" for _ in cards]

        # eng3(Murray)는 그리스어와 card 키가 1:1 일치할 때 원본 card 구분 그대로 사용
        if self.edition_key == "eng3":
            by_card: dict[str, str] = book_data["by_card"]  # type: ignore[assignment]
            grc_keys = [c.card_n for c in cards]
            if len(by_card) == len(grc_keys) and all(k in by_card for k in grc_keys):
                return [by_card[k] for k in grc_keys]

        # eng4(Samuel Butler) 및 card 키가 다른 권은 스트림 정렬 엔진 사용
        stream_book: StreamEnglishBook = book_data["stream"]  # type: ignore[assignment]
        aligned, dropped = stream_book.align_to_cards(cards)
        self.dropped_typos_total += dropped
        return aligned


# ----------------------------------------------------------------------
# 그리스어 + 영문 대역 권별 HTML 생성기
# ----------------------------------------------------------------------
class HomerParallelConverter:
    def __init__(
        self,
        grc_path: Path,
        eng3_path: Path | None = None,
        eng4_path: Path | None = None,
    ):
        self.grc_path = grc_path
        self.eng3_path = eng3_path
        self.eng4_path = eng4_path

        self.work_id = detect_work_id(grc_path)
        self.work_meta = WORKS_META[self.work_id]
        self.tree = ET.parse(grc_path)
        self.root = self.tree.getroot()
        if local_name(self.root.tag) not in ("TEI", "TEI.2"):
            raise ValueError(f"TEI 루트 문서가 아닙니다: <{local_name(self.root.tag)}>")

        self.doc_author = "Homer"
        self.doc_title_grc = self.work_meta["grc_title"]
        self.notes: list[dict[str, str]] = []
        self.empty_eng3_cards: int = 0
        self.empty_eng4_cards: int = 0

        self.grc_url = perseus_blob_url(self.work_id, self.work_meta["grc_file"])
        self.eng3_url = perseus_blob_url(self.work_id, self.work_meta["eng3_file"])
        self.eng4_url = perseus_blob_url(self.work_id, self.work_meta["eng4_file"])

        self.eng3_parser = HomerEnglishParser(eng3_path, "eng3") if (eng3_path and eng3_path.exists()) else None
        self.eng4_parser = HomerEnglishParser(eng4_path, "eng4") if (eng4_path and eng4_path.exists()) else None

    def _find_first(self, parent: ET.Element | None, path_names: list[str]) -> ET.Element | None:
        if parent is None:
            return None
        curr = parent
        for name in path_names:
            found = next((c for c in curr if local_name(c.tag) == name), None)
            if found is None:
                return None
            curr = found
        return curr

    def _find_all_children(self, parent: ET.Element | None, name: str) -> list[ET.Element]:
        if parent is None:
            return []
        return [c for c in parent if local_name(c.tag) == name]

    def _find_all_descendants(self, parent: ET.Element | None, name: str) -> list[ET.Element]:
        if parent is None:
            return []
        return [el for el in parent.iter() if local_name(el.tag) == name]

    def _collect_people_row(self, parent: ET.Element, tag_name: str) -> str:
        vals = [
            extract_person_or_org_names(el)
            for el in self._find_all_children(parent, tag_name)
            if extract_person_or_org_names(el)
        ]
        return ", ".join(dict.fromkeys(vals))

    def _format_resp_stmt(self, resp_el: ET.Element) -> str:
        resps = [full_text(c) for c in resp_el if local_name(c.tag) == "resp" and full_text(c)]
        name_tags = {"persName", "name", "orgName"}
        names = [full_text(c) for c in resp_el if local_name(c.tag) in name_tags and full_text(c)]
        if not names:
            names = [
                full_text(el)
                for el in resp_el.iter()
                if el is not resp_el and local_name(el.tag) in name_tags and full_text(el)
            ]
        r_str = "; ".join(dict.fromkeys(resps))
        n_str = ", ".join(dict.fromkeys(names))
        if r_str and n_str:
            return f"<strong>{esc(r_str)}:</strong> {esc(n_str)}"
        return esc(n_str or r_str or full_text(resp_el))

    def build_citation_html(self) -> str:
        """상단 Credit 1줄 요약 표기."""
        if self.work_id == "tlg001":
            credit = "Homer, Iliad (ed. D. B. Monro & T. W. Allen; tr. A. T. Murray, Samuel Butler)."
        else:
            credit = "Homer, Odyssey (ed. A. T. Murray; tr. A. T. Murray, Samuel Butler)."
        return (
            f"{esc(credit)} Perseus Digital Library "
            f"(<a href=\"{esc(PERSEUS_SITE_URL)}\" target=\"_blank\" rel=\"noopener noreferrer\">{esc(PERSEUS_SITE_URL)}</a>)."
        )

    def build_sources_links_html(self) -> str:
        links = [
            f"<a href='{esc(self.grc_url)}' target='_blank' rel='noopener noreferrer'>{esc(self.work_meta['grc_file'])}</a>"
        ]
        if self.eng3_parser:
            links.append(
                f"<a href='{esc(self.eng3_url)}' target='_blank' rel='noopener noreferrer'>{esc(self.work_meta['eng3_file'])}</a>"
            )
        if self.eng4_parser:
            links.append(
                f"<a href='{esc(self.eng4_url)}' target='_blank' rel='noopener noreferrer'>{esc(self.work_meta['eng4_file'])}</a>"
            )
        return " · ".join(links)

    def extract_header_html(self) -> str:
        header = self._find_first(self.root, ["teiHeader"])
        if header is None:
            return ""

        rows: list[tuple[str, str]] = []
        title_stmt = self._find_first(header, ["fileDesc", "titleStmt"])
        if title_stmt is not None:
            titles = [full_text(t) for t in self._find_all_children(title_stmt, "title") if full_text(t)]
            if titles:
                self.doc_title_grc = titles[0]
                rows.append(("Title", f"{esc(self.work_meta['en_title'])} ({esc(titles[0])})"))
            authors = self._collect_people_row(title_stmt, "author")
            if authors:
                self.doc_author = authors
                rows.append(("Author", esc(authors)))

        rows.append((
            "Greek Edition",
            esc(f"{self.work_meta['grc_editor']} ({self.work_meta['grc_col_sub']})"),
        ))

        translators = []
        if self.eng3_parser:
            translators.append(f"{self.work_meta['eng3_col_title']} ({self.work_meta['eng3_col_sub']})")
        if self.eng4_parser:
            translators.append(f"{self.work_meta['eng4_col_title']} ({self.work_meta['eng4_col_sub']})")
        if translators:
            rows.append(("English Translations", "<br>".join(esc(t) for t in translators)))

        if title_stmt is not None:
            for tag_name, label in [("sponsor", "Sponsor"), ("principal", "Principal"), ("funder", "Funder")]:
                val = self._collect_people_row(title_stmt, tag_name)
                if val:
                    rows.append((label, esc(val)))
            resp_lines = [
                f"<div class='meta-line'>{self._format_resp_stmt(r)}</div>"
                for r in self._find_all_children(title_stmt, "respStmt")
                if full_text(r)
            ]
            if self.eng4_parser:
                resp_lines.append(
                    "<div class='meta-line'><strong>Samuel Butler revision:</strong> Timothy Power, Gregory Nagy</div>"
                )
            if resp_lines:
                rows.append(("Responsibility", "".join(resp_lines)))

        pub_stmt = self._find_first(header, ["fileDesc", "publicationStmt"])
        if pub_stmt is not None:
            pub_lines = []
            for tag_name, label in [("publisher", "Publisher"), ("authority", "Authority"), ("availability", "Availability")]:
                entries = [full_text(el) for el in self._find_all_descendants(pub_stmt, tag_name) if full_text(el)]
                if entries:
                    pub_lines.append(
                        f"<div class='meta-line'><strong>{esc(label)}:</strong> {esc(' / '.join(dict.fromkeys(entries)))}</div>"
                    )
            if pub_lines:
                rows.append(("Publication", "".join(pub_lines)))

        rows.append(("Languages", "Ancient Greek · English"))
        rows.append(("Source XML Files", self.build_sources_links_html()))

        today_str = date.today().isoformat()
        li_items = [
            f"<li><strong>{esc(today_str)} ({esc(EDITION_PUBLISHER)})</strong> "
            f"Converted TEI XML (Greek + A. T. Murray + Samuel Butler) to parallel HTML.</li>"
        ]
        rev_desc = self._find_first(header, ["revisionDesc"])
        if rev_desc is not None:
            for ch in self._find_all_children(rev_desc, "change"):
                when = ch.attrib.get("when", "").strip()
                who = ch.attrib.get("who", "").lstrip("#").strip()
                desc = full_text(ch)
                meta = " ".join(x for x in [when, f"({who})" if who else ""] if x)
                li_items.append(f"<li><strong>{esc(meta)}</strong> {esc(desc)}</li>")

        rev_html = (
            f"<details class='rev-details'>"
            f"<summary>Revision History ({len(li_items)})</summary>"
            f"<ul>{''.join(li_items)}</ul></details>"
        )
        tr_html = "".join(f"<tr><th>{esc(k)}</th><td>{v}</td></tr>" for k, v in rows)
        return (
            "<details class='header-card'>"
            "<summary>Header Metadata (teiHeader)</summary>"
            f"<table class='meta-table'>{tr_html}</table>"
            f"{rev_html}"
            "</details>"
        )

    # ------------------------------------------------------------------
    # 그리스어 인라인 요소 렌더링 (<l> 내부)
    # ------------------------------------------------------------------
    def _render_grc_inline(self, elem: ET.Element, state: dict[str, bool]) -> tuple[str, str]:
        html_parts: list[str] = []
        plain_parts: list[str] = []

        if elem.text:
            html_parts.append(esc(elem.text))
            plain_parts.append(elem.text)

        for ch in elem:
            ctag = local_name(ch.tag)
            if ctag == "milestone":
                if ch.attrib.get("unit", "").strip().lower() == "para":
                    state["is_para"] = True
            elif ctag == "del":
                inner_h, _ = self._render_grc_inline(ch, state)
                tip = f"del (삭제) {format_attrs(ch)}".strip()
                html_parts.append(
                    f"<span class='tei-del' data-tip='{esc(tip)}'>"
                    f"<span class='crit-br'>[</span>{inner_h}<span class='crit-br'>]</span></span>"
                )
            elif ctag == "add":
                inner_h, inner_p = self._render_grc_inline(ch, state)
                tip = f"add (추가) {format_attrs(ch)}".strip()
                html_parts.append(
                    f"<span class='tei-add' data-tip='{esc(tip)}'>"
                    f"<span class='crit-br'>⟨</span>{inner_h}<span class='crit-br'>⟩</span></span>"
                )
                plain_parts.append(inner_p)
            elif ctag == "supplied":
                inner_h, inner_p = self._render_grc_inline(ch, state)
                tip = f"supplied (보충) {format_attrs(ch)}".strip()
                html_parts.append(
                    f"<span class='tei-supplied' data-tip='{esc(tip)}'>"
                    f"<span class='crit-br'>⟨</span>{inner_h}<span class='crit-br'>⟩</span></span>"
                )
                plain_parts.append(inner_p)
            elif ctag == "gap":
                detail = ch.attrib.get("extent") or ch.attrib.get("reason") or "lacuna"
                tip = f"gap ({format_attrs(ch)})"
                html_parts.append(f"<span class='tei-gap' data-tip='{esc(tip)}'>[…{esc(detail)}]</span>")
            elif ctag == "unclear":
                inner_h, inner_p = self._render_grc_inline(ch, state)
                html_parts.append(f"<span class='tei-unclear' data-tip='unclear'>{inner_h}</span>")
                plain_parts.append(inner_p)
            elif ctag == "note":
                idx = len(self.notes) + 1
                note_txt = full_text(ch)
                meta = format_attrs(ch)
                self.notes.append({"idx": str(idx), "text": note_txt, "meta": meta})
                preview = note_txt if len(note_txt) <= 180 else note_txt[:180] + "…"
                tip = f"Note {idx}" + (f" ({meta})" if meta else "") + f": {preview}"
                html_parts.append(
                    f"<a href='#fn-{idx}' id='fnref-{idx}' class='tei-note-ref' data-tip='{esc(tip)}'>[n.{idx}]</a>"
                )
            elif ctag == "app":
                lem_el = next((c for c in ch if local_name(c.tag) == "lem"), None)
                rdg_els = [c for c in ch if local_name(c.tag) == "rdg"]
                lem_h, lem_p = self._render_grc_inline(lem_el, state) if lem_el is not None else ("", "")
                rdg_parts = [full_text(r) for r in rdg_els if full_text(r)]
                tip = "app (rdg): " + (" ; ".join(rdg_parts) if rdg_parts else "none")
                html_parts.append(f"<span class='tei-app' data-tip='{esc(tip)}'>{lem_h}</span>")
                plain_parts.append(lem_p)
            elif ctag in ("hi", "emph", "foreign"):
                inner_h, inner_p = self._render_grc_inline(ch, state)
                html_parts.append(f"<em class='tei-{ctag}'>{inner_h}</em>")
                plain_parts.append(inner_p)
            else:
                inner_h, inner_p = self._render_grc_inline(ch, state)
                html_parts.append(inner_h)
                plain_parts.append(inner_p)

            if ch.tail:
                html_parts.append(esc(ch.tail))
                plain_parts.append(ch.tail)

        return clean_ws("".join(html_parts)), clean_ws("".join(plain_parts))

    def _parse_book_cards(self, book_div: ET.Element, book_num: int) -> list[CardBlock]:
        lines: list[LineItem] = []
        current_card = "1"
        seq_counter = 0

        def walk(node: ET.Element, q_depth: int) -> None:
            nonlocal current_card, seq_counter
            for ch in node:
                ctag = local_name(ch.tag)
                if ctag == "milestone":
                    if ch.attrib.get("unit", "").strip().lower() == "card":
                        n_val = ch.attrib.get("n", "").strip()
                        if n_val:
                            current_card = n_val
                elif ctag == "q":
                    walk(ch, q_depth + 1)
                elif ctag == "l":
                    seq_counter += 1
                    n_attr = ch.attrib.get("n", "").strip() or str(seq_counter)
                    line_int = parse_line_int(n_attr, seq_counter) or seq_counter
                    state = {"is_para": False}
                    line_html, line_plain = self._render_grc_inline(ch, state)
                    lines.append(
                        LineItem(
                            n=n_attr,
                            line_num=line_int,
                            html_text=line_html,
                            plain_text=line_plain,
                            is_para=state["is_para"],
                            q_depth=q_depth,
                            card_n=current_card,
                        )
                    )
                else:
                    walk(ch, q_depth)

        walk(book_div, 0)

        cards: list[CardBlock] = []
        for item in lines:
            if not cards or cards[-1].card_n != item.card_n:
                cards.append(
                    CardBlock(
                        card_n=item.card_n,
                        start_line=item.line_num,
                        end_line=item.line_num,
                        lines=[item],
                    )
                )
            else:
                cards[-1].lines.append(item)
                cards[-1].end_line = item.line_num

        if self.eng3_parser:
            eng3_aligned = self.eng3_parser.align_to_cards(book_num, cards)
            for c, txt in zip(cards, eng3_aligned):
                c.eng3_html = txt
                if not txt.strip():
                    self.empty_eng3_cards += 1
        if self.eng4_parser:
            eng4_aligned = self.eng4_parser.align_to_cards(book_num, cards)
            for c, txt in zip(cards, eng4_aligned):
                c.eng4_html = txt
                if not txt.strip():
                    self.empty_eng4_cards += 1

        return cards

    def _render_cards_html(self, cards: list[CardBlock], book_num: int) -> str:
        blocks_html: list[str] = []
        used_line_ids: set[str] = set()

        for c_idx, card in enumerate(cards):
            line_rows: list[str] = []
            for l_idx, item in enumerate(card.lines):
                base_id = f"l-{item.n}"
                line_id = base_id
                dup_i = 2
                while line_id in used_line_ids:
                    line_id = f"{base_id}-{dup_i}"
                    dup_i += 1
                used_line_ids.add(line_id)

                classes = ["verse-row"]
                if item.is_para and not (c_idx == 0 and l_idx == 0):
                    classes.append("para-start")
                if item.line_num % 5 == 0 or item.line_num == 1:
                    classes.append("line-major")
                if item.q_depth == 1:
                    classes.append("in-speech")
                elif item.q_depth >= 2:
                    classes.append("in-speech-nested")

                speech_tip = ""
                if item.q_depth == 1:
                    speech_tip = " data-tip='Direct speech (<q>)'"
                elif item.q_depth >= 2:
                    speech_tip = " data-tip='Nested direct speech (<q> inside <q>)'"

                line_rows.append(
                    f"          <div class='{' '.join(classes)}' id='{esc(line_id)}' data-line='{esc(item.n)}'>"
                    f"<span class='line-no' aria-hidden='true'>{esc(item.n)}</span>"
                    f"<span class='verse-text' lang='grc'{speech_tip}>{item.html_text}</span>"
                    f"</div>"
                )

            card_range = (
                f"{card.start_line}–{card.end_line}"
                if card.start_line != card.end_line
                else str(card.start_line)
            )
            eng3_inner = card.eng3_html or "<p class='eng-p eng-empty'>—</p>"
            eng4_inner = card.eng4_html or "<p class='eng-p eng-empty'>—</p>"

            blocks_html.append(
                f"      <section class='card-block' id='card-{esc(card.card_n)}' "
                f"data-book='{book_num}' data-card='{esc(card.card_n)}' "
                f"data-start='{card.start_line}' data-end='{card.end_line}'>\n"
                f"        <div class='card-col card-col-grc'>\n"
                f"          <div class='card-badge' data-tip='Lines {esc(card_range)}'>"
                f"Book {book_num} · ll. {esc(card_range)}</div>\n"
                + "\n".join(line_rows)
                + "\n        </div>\n"
                f"        <div class='card-col card-col-eng card-col-eng3' lang='en'>\n"
                f"          <div class='col-inline-label'>A. T. Murray</div>\n"
                f"          {eng3_inner}\n"
                f"        </div>\n"
                f"        <div class='card-col card-col-eng card-col-eng4' lang='en'>\n"
                f"          <div class='col-inline-label'>Samuel Butler</div>\n"
                f"          {eng4_inner}\n"
                f"        </div>\n"
                f"      </section>"
            )

        return "\n".join(blocks_html)

    def _build_book_nav_html(self, current_book: int, total_books: int) -> str:
        slug = self.work_meta["slug"]
        en_title = self.work_meta["en_title"]
        btns: list[str] = []
        for b in range(1, total_books + 1):
            cls = "sec-nav-btn active" if b == current_book else "sec-nav-btn"
            href = book_filename(slug, b)
            grc_lbl = book_greek_label(self.work_id, b)
            btns.append(
                f"<a class='{cls}' href='{esc(href)}' data-tip='{esc(en_title)} · Book {b} ({esc(grc_lbl)})'>{b}</a>"
            )
        return (
            "\n    <nav class='section-nav-bar' id='sectionNavBar' aria-label='Book navigation'>\n"
            "      <span class='nav-label'>Books</span>\n"
            "      " + "\n      ".join(btns) + "\n"
            "    </nav>"
        )

    def _build_pager_html(self, current_book: int, total_books: int) -> str:
        slug = self.work_meta["slug"]
        en_title = self.work_meta["en_title"]
        prev_html = (
            f"<a class='pager-btn' href='{esc(book_filename(slug, current_book - 1))}'>← Book {current_book - 1}</a>"
            if current_book > 1
            else "<span class='pager-btn is-disabled'>← First Book</span>"
        )
        next_html = (
            f"<a class='pager-btn' href='{esc(book_filename(slug, current_book + 1))}'>Book {current_book + 1} →</a>"
            if current_book < total_books
            else "<span class='pager-btn is-disabled'>Last Book →</span>"
        )
        return (
            f"<nav class='book-pager' aria-label='Previous and next book'>"
            f"{prev_html}"
            f"<a class='pager-home' href='index.html'>{esc(en_title)} Index</a>"
            f"{next_html}"
            f"</nav>"
        )

    def _build_footnotes_html(self) -> str:
        if not self.notes:
            return ""
        items = []
        for n in self.notes:
            meta_html = f" <span class='fn-meta'>({esc(n['meta'])})</span>" if n["meta"] else ""
            items.append(
                f"<li id='fn-{n['idx']}'>"
                f"<span class='fn-text'>{esc(n['text'])}</span>{meta_html} "
                f"<a href='#fnref-{n['idx']}' class='fn-back'>↩</a></li>"
            )
        return f"<section class='footnotes'><h3>Notes / 주석</h3><ol>{''.join(items)}</ol></section>"

    def convert_all_books(self, out_dir: Path) -> list[dict[str, object]]:
        out_dir.mkdir(parents=True, exist_ok=True)
        header_html = self.extract_header_html()
        citation_html = self.build_citation_html()
        sources_links_html = self.build_sources_links_html()

        body_el = self._find_first(self.root, ["text", "body"])
        if body_el is None:
            raise ValueError(f"<body> 요소를 찾을 수 없습니다: {self.grc_path.name}")

        book_divs = [
            el for el in body_el.iter()
            if local_name(el.tag) == "div"
            and el.attrib.get("subtype", "").strip().lower() == "book"
            and el.attrib.get("n", "").strip().isdigit()
        ]
        if not book_divs:
            raise ValueError(f"Book div를 찾을 수 없습니다: {self.grc_path.name}")

        book_divs.sort(key=lambda d: int(d.attrib["n"].strip()))
        total_books = len(book_divs)
        slug = self.work_meta["slug"]
        en_title = self.work_meta["en_title"]

        results: list[dict[str, object]] = []

        for book_div in book_divs:
            book_num = int(book_div.attrib["n"].strip())
            self.notes = []

            cards = self._parse_book_cards(book_div, book_num)
            total_lines = sum(len(c.lines) for c in cards)
            body_html = self._render_cards_html(cards, book_num)
            footnotes_html = self._build_footnotes_html()
            book_nav_html = self._build_book_nav_html(book_num, total_books)
            pager_html = self._build_pager_html(book_num, total_books)

            grc_book_lbl = book_greek_label(self.work_id, book_num)
            page_title = f"{en_title} · Book {book_num}"
            crumb_current = f"{en_title} · Book {book_num} · {grc_book_lbl} ({total_lines:,} lines)"
            out_name = book_filename(slug, book_num)

            html_output = (
                BOOK_HTML_TEMPLATE
                .replace("__SITE_TITLE__", esc(SITE_TITLE))
                .replace("__SITE_SUBTITLE_PREFIX__", esc(SITE_SUBTITLE_PREFIX))
                .replace("__EDITION_SINCE__", esc(EDITION_SINCE))
                .replace("__PAGE_TITLE__", esc(page_title))
                .replace("__CRUMB_CURRENT__", esc(crumb_current))
                .replace("__WORK_EN__", esc(en_title))
                .replace("__BOOK_GRC_LABEL__", esc(grc_book_lbl))
                .replace("__BOOK_NUM__", str(book_num))
                .replace("__LINE_COUNT__", f"{total_lines:,}")
                .replace("__GRC_COL_TITLE__", esc(self.work_meta["grc_col_title"]))
                .replace("__GRC_COL_SUB__", esc(self.work_meta["grc_col_sub"]))
                .replace("__ENG3_COL_TITLE__", esc(self.work_meta["eng3_col_title"]))
                .replace("__ENG3_COL_SUB__", esc(self.work_meta["eng3_col_sub"]))
                .replace("__ENG4_COL_TITLE__", esc(self.work_meta["eng4_col_title"]))
                .replace("__ENG4_COL_SUB__", esc(self.work_meta["eng4_col_sub"]))
                .replace("__CITATION_HTML__", citation_html)
                .replace("__SOURCES_LINKS_HTML__", sources_links_html)
                .replace("__DEPLOY_URL__", esc(DEPLOY_URL))
                .replace("__THIS_REPO_URL__", esc(THIS_REPO_URL))
                .replace("__HEADER__", header_html)
                .replace("__BOOK_NAV__", book_nav_html)
                .replace("__BODY__", body_html)
                .replace("__PAGER__", pager_html)
                .replace("__FOOTNOTES__", footnotes_html)
            )

            (out_dir / out_name).write_text(html_output, encoding="utf-8")

            results.append({
                "work_id": self.work_id,
                "slug": slug,
                "en_title": en_title,
                "grc_book": grc_book_lbl,
                "book": book_num,
                "lines": total_lines,
                "cards": len(cards),
                "href": out_name,
            })

        return results


# ----------------------------------------------------------------------
# HTML 템플릿 (대역 4모드 + 넓은 화면 6보격 1행 고정 폭 계산)
# ----------------------------------------------------------------------
BOOK_HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="el">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>__PAGE_TITLE__ — __SITE_TITLE__</title>
<meta name="generator" content="ALEXANDREIA Press TEI-to-HTML Converter (Since __EDITION_SINCE__)">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Noto+Sans+KR:wght@400;500;600&family=Noto+Serif:ital,wght@0,400;0,600;1,400&display=swap" rel="stylesheet">
<style>
  :root {
    --bg: #f3ede0;
    --surface: #faf6ec;
    --paper: #faf6ec;
    --ink: #252019;
    --text: #252019;
    --muted: #625849;
    --border: #d5cab4;
    --accent: #204468;
    --accent-soft: #e6ecf0;
    --line-no-minor: #aba08d;
    --line-no-major: #6e6250;
    --speech-bar: #c9bca4;
    --speech-bar-nested: #9a8d77;
    --reader-max: 1320px;
    --greek-font: "Gentium Plus", "New Athena Unicode", "Noto Serif", "Palatino Linotype", Georgia, serif;
    --eng-font: "Noto Serif", "Palatino Linotype", Georgia, "Times New Roman", serif;
    --ui-font: "Noto Sans KR", -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
  }
  body.view-both {
    --reader-max: 1760px;
  }
  * { box-sizing: border-box; }
  html { scroll-behavior: smooth; }
  body {
    margin: 0;
    background: var(--bg);
    color: var(--ink);
    font-family: var(--greek-font);
    line-height: 1.72;
    font-size: 17.5px;
    -webkit-font-smoothing: antialiased;
  }

  /* 상단 사이트 헤더 (Plato 개별 문서와 통일된 규격) */
  .site-header-wrap {
    max-width: calc(var(--reader-max) + 40px);
    margin: 0 auto;
    padding: 0 1.25rem;
    font-family: var(--ui-font);
    font-size: 16px;
    line-height: 1.5;
    transition: max-width 0.2s ease;
  }
  .site-header-wrap .header-top {
    display: flex;
    flex-wrap: wrap;
    align-items: flex-end;
    justify-content: space-between;
    gap: 0.75rem 1rem;
    margin: 0 -1.25rem;
    padding: 1.25rem 1.25rem 0.9rem;
    background-color: var(--bg);
    border-bottom: 1px solid var(--border);
  }
  .site-header-wrap .header-top h1 {
    margin: 0;
    font-family: "Noto Serif", Georgia, "Times New Roman", serif;
    font-size: 1.9rem;
    font-weight: 600;
    letter-spacing: -0.01em;
    color: var(--text);
  }
  .site-header-wrap .header-top h1 a { color: inherit; text-decoration: none; transition: color 0.14s ease; }
  .site-header-wrap .header-top h1 a:hover { color: var(--accent); }
  .site-header-wrap .header-top .subtitle {
    margin: 0.25rem 0 0;
    color: var(--muted);
    font-size: 0.94rem;
    font-family: "Noto Serif", "Noto Sans KR", Georgia, serif;
  }
  .site-header-wrap .header-top .subtitle a { color: var(--accent); text-decoration: none; }
  .site-header-wrap .header-top .subtitle a:hover { text-decoration: underline; }
  .site-header-wrap .header-top .subtitle .crumb-sep { margin: 0 0.35rem; color: #968a77; }
  .site-header-wrap .header-top .subtitle .crumb-current { color: var(--text); font-weight: 600; }
  .site-meta-header {
    border-bottom: 2px solid var(--accent);
    padding-bottom: 1.15rem;
  }

  .sources {
    margin-top: 0.85rem;
    display: flex;
    flex-direction: column;
    gap: 0.25rem;
    font-size: 0.82rem;
    color: var(--muted);
  }
  .source-row { display: flex; flex-wrap: wrap; align-items: baseline; gap: 0.45rem; }
  .source-label { font-weight: 600; color: var(--text); min-width: 128px; }
  .source-val { flex: 1; min-width: 200px; }
  .sources a { color: var(--accent); text-decoration: none; word-break: break-all; }
  .sources a:hover { text-decoration: underline; }

  /* 스티키 툴바 (번역 대역 선택 + Clean + 검색창) */
  .toolbar {
    position: sticky;
    top: 0;
    z-index: 150;
    margin-top: 1rem;
    background: var(--bg);
    backdrop-filter: blur(6px);
    border-top: 1px solid var(--border);
    border-bottom: 1px solid var(--border);
    padding: 0.48rem 0;
    font-family: var(--ui-font);
    font-size: 13px;
    transition: box-shadow 0.16s ease, border-color 0.16s ease;
  }
  .toolbar.is-scrolled {
    border-bottom-color: #c5b89e;
    box-shadow: 0 4px 14px rgba(37, 32, 25, 0.10);
  }
  .toolbar.has-stuck-subbar { border-bottom-color: var(--border); box-shadow: none; }
  .toolbar-inner {
    width: calc(100% - 2.5rem);
    max-width: var(--reader-max);
    margin: 0 auto;
    display: flex;
    flex-wrap: wrap;
    justify-content: flex-end;
    gap: 0.45rem 0.65rem;
    align-items: center;
    transition: max-width 0.2s ease;
  }
  .toolbar-title-group {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    margin-right: auto;
    min-width: 0;
  }
  .toolbar-home {
    display: inline-flex; align-items: center; justify-content: center;
    color: var(--accent); text-decoration: none; padding: 4px; border-radius: 6px;
    flex-shrink: 0;
  }
  .toolbar-home:hover { background: var(--accent-soft); color: #173350; }
  .toolbar-crumb-sep { color: #968a77; font-size: 0.95rem; font-weight: 500; user-select: none; flex-shrink: 0; }
  .toolbar .title-mini {
    font-family: "Noto Serif", Georgia, serif;
    font-size: 1.1rem;
    font-weight: 700;
    line-height: 1.3;
    color: var(--text);
    white-space: nowrap;
  }

  /* 번역 대역 선택 세그먼트 */
  .toolbar-actions {
    display: inline-flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 6px;
    flex-shrink: 0;
  }
  .trans-seg {
    display: inline-flex;
    border: 1px solid var(--border);
    border-radius: 8px;
    overflow: hidden;
    background: var(--surface);
  }
  .trans-seg .trans-btn {
    border: none;
    border-radius: 0;
    background: transparent;
    color: var(--muted);
    padding: 5px 10px;
    font-family: var(--ui-font);
    font-size: 12px;
    font-weight: 500;
    cursor: pointer;
    line-height: 1.35;
    white-space: nowrap;
    transition: background-color 0.14s ease, color 0.14s ease;
  }
  .trans-seg .trans-btn + .trans-btn { border-left: 1px solid var(--border); }
  .trans-seg .trans-btn:hover:not(.active) { background: var(--accent-soft); color: var(--accent); }
  .trans-seg .trans-btn.active { background: var(--accent); color: #faf6ec; font-weight: 600; }

  .toolbar-actions .clean-btn {
    border: 1px solid var(--border);
    background: var(--surface);
    color: var(--text);
    padding: 5px 10px;
    border-radius: 8px;
    cursor: pointer;
    font-size: 12px;
    font-weight: 500;
    font-family: inherit;
    line-height: 1.35;
  }
  .toolbar-actions .clean-btn:hover { border-color: var(--accent); color: var(--accent); }
  .toolbar-actions .clean-btn.active { background: var(--accent); color: #faf6ec; border-color: var(--accent); }

  /* 검색창 */
  .search-box { width: 520px; max-width: 100%; position: relative; flex-shrink: 0; }
  .search-input-wrap { display: flex; align-items: stretch; gap: 0.3rem; }
  .search-field { position: relative; flex: 1; min-width: 0; display: flex; align-items: center; }
  .search-icon {
    position: absolute; left: 0.62rem; width: 14px; height: 14px;
    color: var(--muted); pointer-events: none; flex-shrink: 0;
  }
  .search-box input {
    width: 100%; min-width: 0;
    padding: 0.4rem 0.6rem 0.4rem 1.88rem;
    border: 1px solid var(--border); border-radius: 8px;
    background: var(--surface); color: var(--text);
    font-size: 0.88rem; font-family: var(--greek-font); outline: none;
    transition: border-color 0.15s ease, box-shadow 0.15s ease;
  }
  .search-box input::placeholder { font-family: var(--ui-font); font-size: 0.78rem; color: var(--muted); }
  .search-box input:focus { border-color: var(--accent); box-shadow: 0 0 0 3px rgba(32, 68, 104, 0.14); }
  .greek-mode-btn {
    flex-shrink: 0; padding: 0 0.52rem;
    border: 1px solid var(--border); border-radius: 8px;
    background: var(--surface); color: var(--muted);
    font-family: "Noto Serif", Georgia, serif; font-size: 0.82rem; font-weight: 600;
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
    border: none; border-radius: 0; background: transparent; color: var(--muted);
    padding: 0 0.48rem; font-family: var(--ui-font); font-size: 0.76rem; font-weight: 500;
    cursor: pointer; user-select: none;
  }
  .search-mode-seg .seg-btn + .seg-btn { border-left: 1px solid var(--border); }
  .search-mode-seg .seg-btn:hover:not(.active) { background: var(--accent-soft); color: var(--accent); }
  .search-mode-seg .seg-btn.active { background: var(--accent); color: #faf6ec; font-weight: 600; }
  .search-submit-btn {
    flex-shrink: 0; padding: 0 0.7rem;
    border: 1px solid var(--accent); border-radius: 8px;
    background: var(--accent); color: #faf6ec;
    font-family: var(--ui-font); font-size: 0.78rem; font-weight: 600;
    cursor: pointer; user-select: none;
  }
  .search-submit-btn:hover { background: #173350; border-color: #173350; }
  .greek-keymap-hint {
    display: none; position: absolute; top: calc(100% + 0.35rem); left: 0; right: 0; z-index: 95;
    flex-wrap: wrap; align-items: center; gap: 0.25rem 0.55rem;
    padding: 0.4rem 0.65rem; background: var(--surface);
    border: 1px solid var(--border); border-radius: 6px;
    box-shadow: 0 4px 12px rgba(37, 32, 25, 0.10);
    font-size: 0.72rem; color: var(--muted); line-height: 1.4;
  }
  .greek-keymap-hint::before { content: ""; position: absolute; left: 0; right: 0; top: -0.45rem; height: 0.45rem; }
  .search-box.greek-on.hint-open .greek-keymap-hint,
  .search-box.greek-on:has(.greek-mode-btn:hover) .greek-keymap-hint,
  .search-box.greek-on .greek-keymap-hint:hover { display: flex; }
  .greek-keymap-hint b { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; color: var(--accent); font-weight: 600; }
  .greek-keymap-hint .hint-sep { color: #b9ac95; }

  /* 본문 카드 */
  .container {
    width: calc(100% - 2.5rem);
    max-width: var(--reader-max);
    margin: 22px auto 64px;
    padding: 32px 42px;
    background: var(--paper);
    border: 1px solid var(--border);
    border-radius: 10px;
    box-shadow: 0 2px 10px rgba(37, 32, 25, 0.06);
    transition: max-width 0.2s ease;
  }
  .header-card, .legend-card {
    font-family: var(--ui-font);
    font-size: 13.5px;
    line-height: 1.6;
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 12px 16px;
    margin-bottom: 16px;
    background: #f5efe2;
  }
  .header-card summary, .legend-card summary { font-weight: 700; cursor: pointer; color: var(--text); }
  .meta-table { width: 100%; border-collapse: collapse; margin-top: 10px; }
  .meta-table th, .meta-table td { text-align: left; vertical-align: top; padding: 6px 8px; border-top: 1px solid #e0d7c5; }
  .meta-table th { width: 160px; color: #594f41; font-weight: 600; }
  .meta-table a { color: var(--accent); text-decoration: none; word-break: break-all; }
  .meta-table a:hover { text-decoration: underline; }
  .meta-line { margin-bottom: 3px; }
  .rev-details { margin-top: 10px; }
  .rev-details ul { margin: 6px 0 0 18px; padding: 0; }
  .legend-grid { display: flex; flex-wrap: wrap; gap: 7px 16px; margin-top: 10px; padding-top: 10px; border-top: 1px solid #e0d7c5; }

  /* 스티키 서브바 (검색 결과 + Book 1–24 이동) */
  .doc-sticky-subbar {
    position: sticky;
    top: calc(var(--toolbar-h, 54px) - 1px);
    z-index: 60;
    margin: 0 -42px 20px;
    background: rgba(250, 246, 236, 0.98);
    backdrop-filter: blur(6px);
    transition: box-shadow 0.16s ease;
  }
  .doc-sticky-subbar.is-stuck { box-shadow: 0 5px 14px rgba(37, 32, 25, 0.11); }

  .doc-search-panel {
    display: none;
    padding: 10px 42px;
    border-top: 1px solid var(--border);
    border-bottom: 1px solid var(--border);
    font-family: var(--ui-font);
    font-size: 0.84rem;
    line-height: 1.45;
  }
  .doc-search-panel.active { display: block; }
  .doc-search-meta { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 0.55rem 0.9rem; }
  .doc-search-status { font-weight: 500; color: var(--text); display: flex; flex-wrap: wrap; align-items: baseline; line-height: 1.5; }
  .status-prefix { color: var(--muted); font-weight: 500; margin-right: 0.32em; }
  .status-query { font-family: var(--greek-font); font-weight: 700; color: var(--text); font-size: 1.04em; }
  .status-lemma-note { color: var(--muted); font-weight: 500; margin-left: 0.28em; }
  .status-lemma-grc { font-family: var(--greek-font); font-weight: 600; color: var(--text); }
  .status-sep { color: #a89c87; font-weight: 400; margin: 0 0.34em; }
  .status-stats { font-weight: 600; color: var(--text); }
  .status-empty { color: var(--muted); font-weight: 500; }
  .doc-search-controls { display: flex; flex-wrap: wrap; align-items: center; gap: 0.5rem; }
  .doc-hit-nav { display: inline-flex; align-items: center; gap: 4px; margin-right: 2px; }
  .doc-hit-nav.is-hidden { display: none; }
  .doc-hit-counter {
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 0.78rem; font-weight: 600; color: var(--accent);
    background: var(--accent-soft); padding: 0.18rem 0.5rem;
    border-radius: 999px; min-width: 54px; text-align: center;
  }
  .doc-search-controls button {
    border: 1px solid var(--border); background: var(--surface); color: var(--text);
    padding: 0.24rem 0.62rem; border-radius: 6px; cursor: pointer;
    font-size: 0.8rem; font-family: inherit; user-select: none;
  }
  .doc-search-controls button:hover { border-color: var(--accent); color: var(--accent); }
  .doc-search-controls .filter-toggle-btn { color: var(--muted); }
  .doc-search-controls .filter-toggle-btn.active { background: var(--accent); border-color: var(--accent); color: #faf6ec; font-weight: 500; }
  .doc-search-controls .filter-toggle-btn.is-hidden { display: none; }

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

  .section-nav-bar {
    padding: 8px 42px;
    border-top: 1px solid var(--border);
    border-bottom: 1px solid var(--border);
    display: flex;
    flex-wrap: wrap;
    gap: 4px;
    align-items: center;
    font-family: var(--ui-font);
    font-size: 12px;
    line-height: 1.4;
  }
  .doc-search-panel.active + .section-nav-bar { border-top: none; }
  .section-nav-bar .nav-label { font-weight: 600; color: var(--muted); margin-right: 4px; font-size: 11.5px; user-select: none; }
  .sec-nav-btn {
    display: inline-flex; align-items: center; justify-content: center;
    min-width: 28px; padding: 2.5px 7px;
    border: 1px solid #cec2ab; border-radius: 6px;
    background: var(--surface); color: var(--text);
    text-decoration: none; font-weight: 500;
  }
  .sec-nav-btn:hover { background: var(--accent-soft); border-color: var(--accent); color: var(--accent); }
  .sec-nav-btn.active { background: var(--accent); border-color: var(--accent); color: #faf6ec; font-weight: 600; }

  /* 권 제목 헤더 */
  .book-heading {
    display: flex;
    flex-wrap: wrap;
    align-items: baseline;
    justify-content: space-between;
    gap: 0.5rem 1rem;
    margin: 0.15rem 0 0.85rem;
    padding-bottom: 0.6rem;
    border-bottom: 1.5px solid var(--border);
  }
  .book-heading h2 {
    margin: 0;
    font-family: "Noto Serif", Georgia, serif;
    font-size: 1.4rem;
    font-weight: 600;
    color: var(--accent);
  }
  .book-heading .book-grc-sub {
    font-weight: 400;
    color: var(--muted);
    margin-left: 0.5rem;
    font-size: 1.08rem;
  }
  .book-heading .book-meta-count {
    font-family: var(--ui-font);
    font-size: 0.82rem;
    color: var(--muted);
  }

  /* 대역 컬럼 헤더 바 & Grid 제어 */
  .parallel-col-headers,
  .card-block {
    display: grid;
    grid-template-columns: minmax(0, 1.08fr) minmax(0, 1fr);
    column-gap: 2.1rem;
  }
  body.view-grc .parallel-col-headers,
  body.view-grc .card-block {
    grid-template-columns: minmax(0, 1fr);
  }
  body.view-both .parallel-col-headers,
  body.view-both .card-block {
    grid-template-columns: minmax(0, 1.08fr) minmax(0, 1fr) minmax(0, 1fr);
    column-gap: 1.75rem;
  }

  /* 넓은 화면 6보격 1행 고정 모드 (JS가 최장 행 실측 후 --grc-col-w 설정) */
  body.grc-nowrap .parallel-col-headers,
  body.grc-nowrap .card-block {
    grid-template-columns: var(--grc-col-w, 590px) minmax(0, 1fr);
  }
  body.grc-nowrap.view-both .parallel-col-headers,
  body.grc-nowrap.view-both .card-block {
    grid-template-columns: var(--grc-col-w, 590px) minmax(0, 1fr) minmax(0, 1fr);
  }
  body.grc-nowrap.view-grc .parallel-col-headers,
  body.grc-nowrap.view-grc .card-block {
    grid-template-columns: minmax(0, 1fr);
  }
  body.grc-nowrap .verse-text {
    white-space: nowrap;
    width: max-content;
  }

  /* 모드별 컬럼 표시/숨김 */
  body.view-grc .col-head-eng3,
  body.view-grc .col-head-eng4,
  body.view-grc .card-col-eng3,
  body.view-grc .card-col-eng4 { display: none; }

  body.view-murray .col-head-eng4,
  body.view-murray .card-col-eng4 { display: none; }

  body.view-butler .col-head-eng3,
  body.view-butler .card-col-eng3 { display: none; }

  .parallel-col-headers {
    padding: 0 0 0.65rem;
    margin-bottom: 0.45rem;
    border-bottom: 1px solid #dfd5c2;
    font-family: var(--ui-font);
  }
  .col-head-cell { min-width: 0; padding-left: 0; }
  .col-head-grc { padding-left: 3.1rem; }
  .col-head-eng3,
  .col-head-eng4 {
    border-left: 1px solid #e2d8c5;
    padding-left: 1.45rem;
  }
  .col-head-title {
    font-family: "Noto Serif", Georgia, serif;
    font-size: 0.96rem;
    font-weight: 600;
    color: var(--accent);
    line-height: 1.3;
  }
  .col-head-sub { font-size: 0.76rem; color: var(--muted); margin-top: 0.14rem; }

  /* 본문 Card 블록 */
  .card-block {
    padding: 0.9rem 0 1.05rem;
    border-bottom: 1px dashed #e3dac7;
    align-items: start;
  }
  .card-block:first-of-type { padding-top: 0.35rem; }
  .card-block:last-of-type { border-bottom: none; }

  .card-col { min-width: 0; }
  .card-col-eng {
    border-left: 1px solid #e2d8c5;
    padding-left: 1.45rem;
    font-family: var(--eng-font);
    font-size: 0.93em;
    line-height: 1.72;
    color: #2f2920;
  }
  .col-inline-label {
    display: none;
    font-family: var(--ui-font);
    font-size: 0.72rem;
    font-weight: 600;
    color: var(--accent);
    margin-bottom: 0.35rem;
    letter-spacing: 0.01em;
  }

  .card-badge {
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 0.71rem;
    font-weight: 600;
    color: #5b7896;
    background: #edf1f4;
    display: inline-block;
    padding: 1px 7px;
    border-radius: 4px;
    margin: 0 0 0.5rem 3.1rem;
    user-select: none;
  }

  /* 그리스어 행번호 & 행 */
  .verse-row {
    display: grid;
    grid-template-columns: 2.55rem minmax(0, 1fr);
    column-gap: 0.55rem;
    align-items: baseline;
    padding: 1px 0;
    scroll-margin-top: calc(var(--sticky-offset, 96px) + 22px);
  }
  .verse-row.para-start { margin-top: 0.72em; }
  .verse-row.line-target {
    background: #e9f0f6;
    border-radius: 4px;
    box-shadow: -6px 0 0 #e9f0f6, 6px 0 0 #e9f0f6;
  }
  .line-no {
    text-align: right;
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 0.68rem;
    line-height: 1;
    color: var(--line-no-minor);
    user-select: none;
    -webkit-user-select: none;
    font-variant-numeric: tabular-nums;
    padding-right: 0.15rem;
  }
  .verse-row.line-major .line-no { color: var(--line-no-major); font-weight: 600; }
  .verse-text { display: block; min-width: 0; word-break: break-word; }

  .verse-row.in-speech .verse-text {
    border-left: 2px solid var(--speech-bar);
    padding-left: 0.7rem;
  }
  .verse-row.in-speech-nested .verse-text {
    border-left: 2px solid var(--speech-bar-nested);
    padding-left: 1.1rem;
  }

  /* 영문 대역 내부 타이포그래피 */
  .eng-p { margin: 0 0 0.78em; text-align: left; }
  .eng-p:last-child { margin-bottom: 0; }
  .eng-empty { color: #a89c87; }
  .eng-line-no {
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 0.64em;
    font-weight: 600;
    color: #9b8f7b;
    vertical-align: super;
    line-height: 0;
    margin: 0 3px 0 1px;
    user-select: none;
    -webkit-user-select: none;
  }
  /* Samuel Butler 번역 내 로마자 표기 그리스어 용어 */
  .eng-term {
    font-style: italic;
    color: #295075;
    border-bottom: 1px dotted #8fa9c2;
    cursor: help;
  }
  .eng-note {
    font-family: var(--ui-font);
    font-size: 0.72em;
    color: var(--accent);
    vertical-align: super;
    cursor: help;
  }

  /* 비평 태그 */
  .tei-del { color: #991b1b; background: #f9eae7; text-decoration: line-through; padding: 0 2px; border-radius: 3px; }
  .tei-add { color: #166534; background: #ebf3e8; border-bottom: 1.5px solid #22c55e; padding: 0 2px; border-radius: 3px; }
  .tei-supplied { color: #1d4ed8; background: #e8eff5; border-bottom: 1.5px dotted #3b82f6; padding: 0 2px; border-radius: 3px; }
  .tei-gap {
    font-family: var(--ui-font); font-size: 0.78em; color: #554c3f;
    background: #efe8d8; border: 1px solid #cec2ab; border-radius: 4px; padding: 0 4px;
  }
  .tei-unclear { color: #594f41; border-bottom: 2px dotted #9c907b; }
  .tei-app { border-bottom: 2px dotted #9333ea; background: #f3ebf5; padding: 0 2px; border-radius: 3px; }
  .tei-note-ref {
    font-family: var(--ui-font); font-size: 0.72em; vertical-align: super;
    color: #b91c1c; text-decoration: none; margin-left: 2px;
  }

  /* Clean 모드 */
  body.clean-mode .document-body .card-badge,
  body.clean-mode .document-body .eng-line-no,
  body.clean-mode .document-body .tei-del,
  body.clean-mode .document-body .tei-note-ref,
  body.clean-mode .document-body .crit-br { display: none; }
  body.clean-mode .document-body .verse-row.in-speech .verse-text,
  body.clean-mode .document-body .verse-row.in-speech-nested .verse-text { border-left: none; padding-left: 0; }
  body.clean-mode .document-body .eng-term { color: inherit; border-bottom: none; }
  body.clean-mode .document-body .tei-add,
  body.clean-mode .document-body .tei-supplied,
  body.clean-mode .document-body .tei-app,
  body.clean-mode .document-body .tei-unclear { background: transparent; border: none; color: inherit; padding: 0; }

  /* 검색 하이라이트 */
  mark.search-hit {
    background: #f3de8a; color: inherit; padding: 0 2px; border-radius: 3px;
    scroll-margin-top: calc(var(--sticky-offset, 96px) + 28px);
  }
  mark.search-hit.current-hit {
    background: #e8c448;
    box-shadow: 0 0 0 2px rgba(184, 146, 74, 0.50);
  }

  /* 하단 이전/다음 권 이동 */
  .book-pager {
    margin-top: 2.2rem; padding-top: 1.2rem; border-top: 1px solid var(--border);
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
    gap: 0.75rem; font-family: var(--ui-font); font-size: 0.86rem;
  }
  .pager-btn, .pager-home {
    display: inline-block; padding: 0.42rem 0.9rem;
    border: 1px solid var(--border); border-radius: 7px;
    background: var(--surface); color: var(--accent);
    text-decoration: none; font-weight: 500;
  }
  .pager-btn:hover:not(.is-disabled), .pager-home:hover { background: var(--accent-soft); border-color: var(--accent); }
  .pager-btn.is-disabled { color: #a89c87; border-color: #e0d7c5; cursor: default; }

  /* 툴팁 & 각주 & 푸터 */
  #floating-tip {
    position: fixed; z-index: 9999; max-width: 360px;
    background: #252019; color: #faf6ec; padding: 7px 11px; border-radius: 6px;
    font-family: var(--ui-font); font-size: 12.5px; line-height: 1.45;
    pointer-events: none; opacity: 0; transition: opacity 0.12s ease;
    box-shadow: 0 4px 14px rgba(37, 32, 25, 0.24);
  }
  #floating-tip.visible { opacity: 1; }

  .footnotes {
    margin-top: 36px; padding-top: 16px; border-top: 1px solid var(--border);
    font-size: 0.86em; color: #463d31;
  }
  .fn-meta { color: #6e6352; font-size: 0.9em; }
  .fn-back { text-decoration: none; color: var(--accent); margin-left: 4px; }

  .doc-footer {
    width: calc(100% - 2.5rem);
    max-width: var(--reader-max);
    margin: 0 auto 3.5rem;
    padding: 1rem 0 0;
    border-top: 1px solid var(--border);
    font-family: var(--ui-font);
    font-size: 0.8rem;
    line-height: 1.5;
    color: var(--muted);
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: baseline;
    gap: 0.5rem 1.5rem;
    transition: max-width 0.2s ease;
  }
  .doc-footer .footer-left, .doc-footer .footer-links { display: flex; flex-wrap: wrap; align-items: baseline; gap: 0.45rem; }
  .doc-footer .footer-links { margin-left: auto; justify-content: flex-end; text-align: right; }
  .doc-footer a { color: var(--accent); text-decoration: none; }
  .doc-footer a:hover { text-decoration: underline; }

  @media (max-width: 1120px) {
    .search-box { width: 100%; }
  }
  @media (max-width: 960px) {
    .parallel-col-headers { display: none; }
    .card-block,
    body.view-both .card-block,
    body.grc-nowrap .card-block,
    body.grc-nowrap.view-both .card-block {
      grid-template-columns: minmax(0, 1fr);
      row-gap: 0.85rem;
    }
    body.grc-nowrap .verse-text {
      white-space: normal;
      width: auto;
    }
    .card-col-eng {
      border-left: none;
      border-top: 1px solid #e6dcc8;
      padding-left: 0;
      padding-top: 0.7rem;
      margin-left: 3.1rem;
    }
    .col-inline-label { display: block; }
  }
  @media (max-width: 720px) {
    .site-header-wrap { padding: 0 0.95rem; }
    .site-header-wrap .header-top { margin: 0 -0.95rem; padding: 0.52rem 0.95rem; gap: 0.4rem; }
    .site-header-wrap .header-top h1 { font-size: 1.24rem; line-height: 1.2; }
    .site-header-wrap .header-top .subtitle { margin-top: 0.08rem; font-size: 0.78rem; }
    .site-meta-header { padding-bottom: 0.85rem; }
    .toolbar-inner { width: calc(100% - 1.9rem); }
    .trans-seg .trans-btn { padding: 4px 7px; font-size: 11px; }
    .container { width: calc(100% - 1.9rem); margin: 14px auto 44px; padding: 20px 16px; }
    .doc-sticky-subbar { margin: 0 -16px 16px; }
    .doc-search-panel, .section-nav-bar { padding: 8px 16px; }
    .doc-footer { width: calc(100% - 1.9rem); }
    .source-label { min-width: auto; }
    .verse-row { grid-template-columns: 2.1rem minmax(0, 1fr); column-gap: 0.4rem; }
    .card-badge { margin-left: 2.5rem; }
    .card-col-eng { margin-left: 2.5rem; }
    body { font-size: 16px; }
  }
  @media print {
    .toolbar, .doc-sticky-subbar, .book-pager, #floating-tip { display: none !important; }
    .container { box-shadow: none; border: none; padding: 0; margin: 12px 0; max-width: 100%; }
  }
</style>
</head>
<body class="view-murray">
  <div class="site-header-wrap" lang="en">
    <div class="header-top" lang="en">
      <div>
        <h1><a href="index.html">__SITE_TITLE__</a></h1>
        <p class="subtitle">
          <a href="index.html">__SITE_SUBTITLE_PREFIX__</a>
          <span class="crumb-sep">&gt;</span>
          <span class="crumb-current">__CRUMB_CURRENT__</span>
        </p>
      </div>
    </div>
    <header class="site-meta-header" lang="en">
      <div class="sources">
        <div class="source-row">
          <span class="source-label">Credit</span>
          <span class="source-val">__CITATION_HTML__</span>
        </div>
        <div class="source-row">
          <span class="source-label">Original Source</span>
          <span class="source-val">__SOURCES_LINKS_HTML__</span>
        </div>
        <div class="source-row">
          <span class="source-label">This Repository</span>
          <span class="source-val"><a href="__DEPLOY_URL__" target="_blank" rel="noopener noreferrer">__DEPLOY_URL__</a> · <a href="__THIS_REPO_URL__" target="_blank" rel="noopener noreferrer">__THIS_REPO_URL__</a></span>
        </div>
      </div>
    </header>
  </div>

  <div class="toolbar" id="docToolbar">
    <div class="toolbar-inner">
      <div class="toolbar-title-group">
        <a class="toolbar-home" href="index.html" title="Index (목록으로)" aria-label="목록으로 돌아가기">
          <svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
            <path d="M3 10.5L12 3l9 7.5"></path>
            <path d="M5 9.5V20a1 1 0 0 0 1 1h4v-6h4v6h4a1 1 0 0 0 1-1V9.5"></path>
          </svg>
        </a>
        <span class="toolbar-crumb-sep" aria-hidden="true">&gt;</span>
        <span class="title-mini">__PAGE_TITLE__</span>
      </div>

      <div class="toolbar-actions" id="toolbarActions">
        <div class="trans-seg" id="transViewSeg" role="group" aria-label="Translation view">
          <button type="button" class="trans-btn" data-view="grc" aria-pressed="false" title="Greek original only">Greek</button>
          <button type="button" class="trans-btn active" data-view="murray" aria-pressed="true" title="Greek with A. T. Murray translation">+ Murray</button>
          <button type="button" class="trans-btn" data-view="butler" aria-pressed="false" title="Greek with Samuel Butler translation">+ Butler</button>
          <button type="button" class="trans-btn" data-view="both" aria-pressed="false" title="3-column comparison: Greek with both translations">+ Both</button>
        </div>
        <button type="button" class="clean-btn" onclick="toggleMode('clean-mode', this)" title="Hide card badges, inline English line numbers, speech bars, and critical markup">Clean</button>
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
              id="docSearchInput"
              placeholder="Search by lemma..."
              aria-label="Search in this book"
              autocomplete="off"
              spellcheck="false"
            >
          </div>
          <button
            type="button"
            id="greekModeBtn"
            class="greek-mode-btn active"
            aria-pressed="true"
            title="Greek Beta Code ON (hover for keymap, click for English/Line number)"
          >αβγ</button>
          <button type="submit" id="docSearchSubmitBtn" class="search-submit-btn">Search</button>
        </form>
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
  </div>

  <main class="container">
    __HEADER__

    <details class="legend-card">
      <summary>Legend / 범례</summary>
      <div class="legend-grid">
        <span><strong style="font-family:ui-monospace,monospace;color:var(--line-no-major);">1, 5, 10…</strong> Line numbers (every line; major at 5-line intervals) / 행번호</span>
        <span><span style="border-left:2px solid var(--speech-bar);padding-left:6px;">Direct speech (&lt;q&gt;) / 직접 발화</span></span>
        <span><span style="border-left:2px solid var(--speech-bar-nested);padding-left:6px;">Nested speech / 중첩 발화</span></span>
        <span><span class="eng-line-no" style="vertical-align:baseline;">5</span> Line milestone in English prose / 영어 대역 행 위치</span>
        <span><span class="eng-term">mênis</span> Transliterated Greek term (Samuel Butler) / 그리스어 로마자 원어 표기</span>
        <span><span class="tei-del">[del]</span> Deletion / 삭제</span>
        <span><span class="tei-add">⟨add⟩</span> Addition / 추가</span>
      </div>
    </details>

    <div class="doc-sticky-subbar" id="docStickySubbar">
      <section class="doc-search-panel" id="docSearchPanel" aria-live="polite">
        <div class="lemma-matches-strip" id="docLemmaStrip"></div>
        <div class="doc-search-meta">
          <div class="doc-search-status" id="docSearchStatus"></div>
          <div class="doc-search-controls">
            <span class="doc-hit-nav is-hidden" id="docHitNav">
              <button type="button" id="docPrevHitBtn" title="Previous match">▲</button>
              <span class="doc-hit-counter" id="docHitCounter">0 / 0</span>
              <button type="button" id="docNextHitBtn" title="Next match">▼</button>
            </span>
            <button type="button" id="docOptExact" class="filter-toggle-btn" aria-pressed="false">Exact Diacritics</button>
            <button type="button" id="docOptWord" class="filter-toggle-btn" aria-pressed="false">Whole Word</button>
            <button type="button" id="docResetSearchBtn">Reset</button>
          </div>
        </div>
      </section>__BOOK_NAV__
    </div>

    <div class="book-heading">
      <h2>__WORK_EN__ · Book __BOOK_NUM__ <span class="book-grc-sub" lang="grc">__BOOK_GRC_LABEL__</span></h2>
      <span class="book-meta-count">__LINE_COUNT__ lines</span>
    </div>

    <div class="parallel-col-headers" aria-hidden="true">
      <div class="col-head-cell col-head-grc">
        <div class="col-head-title">__GRC_COL_TITLE__</div>
        <div class="col-head-sub">__GRC_COL_SUB__</div>
      </div>
      <div class="col-head-cell col-head-eng3">
        <div class="col-head-title">__ENG3_COL_TITLE__</div>
        <div class="col-head-sub">__ENG3_COL_SUB__</div>
      </div>
      <div class="col-head-cell col-head-eng4">
        <div class="col-head-title">__ENG4_COL_TITLE__</div>
        <div class="col-head-sub">__ENG4_COL_SUB__</div>
      </div>
    </div>

    <article class="document-body">
__BODY__
    </article>

    __PAGER__
    __FOOTNOTES__
  </main>

  <footer class="doc-footer">
    <div class="footer-left">
      <span><b>Related Sites :</b></span>
      <a href="https://www.alexandreia.info/" target="_blank" rel="noopener noreferrer">ALEXANDREIA</a>
      <span>·</span>
      <a href="https://www.alexandreia.info/Plato/" target="_blank" rel="noopener noreferrer">Plato’s Dialogues</a>
      <span>·</span>
      <a href="https://www.alexandreia.info/Lexicon/" target="_blank" rel="noopener noreferrer">Ancient Greek Lexicon</a>
    </div>
    <div class="footer-links">
      <span>ALEXANDREIA Press</span>
      <span>·</span>
      <span>Est. 2022</span>
      <span>·</span>
      <a href="mailto:alexandreia.press@gmail.com">alexandreia.press@gmail.com</a>
    </div>
  </footer>

  <div id="floating-tip"></div>

  <script>
    const VALID_VIEWS = ["grc", "murray", "butler", "both"];
    let currentViewMode = "murray";
    let onViewChangeHook = null;

    /* 넓은 화면에서 6보격 그리스어 원문 최장 행을 실측해 줄바꿈 없이 폭 확보 */
    let cachedTopVerseRows = null;
    function getTopLongestVerseRows() {
      if (cachedTopVerseRows) return cachedTopVerseRows;
      const rows = Array.from(document.querySelectorAll(".document-body .verse-row"));
      cachedTopVerseRows = rows
        .map((r) => {
          const vt = r.querySelector(".verse-text");
          const bonus = r.classList.contains("in-speech-nested") ? 5 : (r.classList.contains("in-speech") ? 3 : 0);
          return { row: r, vt, score: (vt ? vt.textContent.length : 0) + bonus };
        })
        .sort((a, b) => b.score - a.score)
        .slice(0, 35);
      return cachedTopVerseRows;
    }

    function updateGreekColumnWidth() {
      const container = document.querySelector("main.container");
      const docBody = document.querySelector(".document-body");
      if (!container || !docBody) return;

      if (currentViewMode === "grc" || window.innerWidth <= 960) {
        document.body.classList.remove("grc-nowrap");
        document.documentElement.style.removeProperty("--grc-col-w");
        return;
      }

      const candidates = getTopLongestVerseRows();
      if (!candidates.length) return;

      const targetMax = currentViewMode === "both" ? 1760 : 1320;
      const rootRem = parseFloat(getComputedStyle(document.documentElement).fontSize) || 17.5;
      const contStyle = getComputedStyle(container);
      const padX = (parseFloat(contStyle.paddingLeft) || 42) + (parseFloat(contStyle.paddingRight) || 42);
      const targetOuterW = Math.min(targetMax, window.innerWidth - 2.5 * rootRem);
      const availW = Math.max(docBody.getBoundingClientRect().width, targetOuterW - padX);
      if (availW <= 0) return;

      document.body.classList.add("grc-nowrap");

      const sampleRow = candidates[0].row;
      const sampleNo = sampleRow.querySelector(".line-no");
      const lineNoW = sampleNo ? sampleNo.getBoundingClientRect().width : 45;
      const rowGap = parseFloat(getComputedStyle(sampleRow).columnGap) || 10;

      let maxTextW = 0;
      for (const c of candidates) {
        if (!c.vt) continue;
        const w = c.vt.getBoundingClientRect().width;
        if (w > maxTextW) maxTextW = w;
      }

      const neededGrcW = Math.ceil(lineNoW + rowGap + maxTextW + 16);
      const sampleCard = docBody.querySelector(".card-block");
      const colGap = sampleCard ? (parseFloat(getComputedStyle(sampleCard).columnGap) || 32) : 32;

      const engCols = currentViewMode === "both" ? 2 : 1;
      const minEngPerCol = currentViewMode === "both" ? 260 : 300;
      const remaining = availW - neededGrcW - colGap * engCols;

      if (remaining >= minEngPerCol * engCols) {
        document.documentElement.style.setProperty("--grc-col-w", neededGrcW + "px");
        document.body.classList.add("grc-nowrap");
      } else {
        document.body.classList.remove("grc-nowrap");
        document.documentElement.style.removeProperty("--grc-col-w");
      }
    }

    function toggleMode(cls, btn) {
      document.body.classList.toggle(cls);
      btn.classList.toggle("active");
      updateGreekColumnWidth();
    }

    /* 번역 대역 보기 전환 (Greek / + Murray / + Butler / + Both) */
    function setTransView(view, save = true) {
      if (!VALID_VIEWS.includes(view)) view = "murray";
      currentViewMode = view;
      VALID_VIEWS.forEach((v) => document.body.classList.remove("view-" + v));
      document.body.classList.add("view-" + view);
      document.querySelectorAll("#transViewSeg .trans-btn").forEach((btn) => {
        const act = btn.getAttribute("data-view") === view;
        btn.classList.toggle("active", act);
        btn.setAttribute("aria-pressed", act ? "true" : "false");
      });
      if (save) {
        try { localStorage.setItem("homer_trans_mode", view); } catch (_) {}
      }
      updateGreekColumnWidth();
      syncStickyMetrics();
      setTimeout(() => { updateGreekColumnWidth(); updateSubbarStuckState(); }, 230);
      if (typeof onViewChangeHook === "function") onViewChangeHook(view);
    }

    const tipBox = document.getElementById("floating-tip");
    document.addEventListener("mouseover", (e) => {
      const target = e.target.closest("[data-tip]");
      if (!target) return;
      tipBox.textContent = target.getAttribute("data-tip");
      tipBox.classList.add("visible");
    });
    document.addEventListener("mousemove", (e) => {
      if (!tipBox.classList.contains("visible")) return;
      const x = Math.min(e.clientX + 14, window.innerWidth - tipBox.offsetWidth - 16);
      const y = Math.min(e.clientY + 18, window.innerHeight - tipBox.offsetHeight - 16);
      tipBox.style.left = x + "px";
      tipBox.style.top = y + "px";
    });
    document.addEventListener("mouseout", (e) => {
      const target = e.target.closest("[data-tip]");
      if (target) tipBox.classList.remove("visible");
    });

    const toolbarEl = document.getElementById("docToolbar");
    const subbarEl = document.getElementById("docStickySubbar");

    function syncStickyMetrics() {
      const tbH = toolbarEl ? Math.floor(toolbarEl.getBoundingClientRect().height) : 0;
      const subH = subbarEl ? Math.floor(subbarEl.getBoundingClientRect().height) : 0;
      document.documentElement.style.setProperty("--toolbar-h", tbH + "px");
      document.documentElement.style.setProperty("--sticky-offset", (tbH + subH) + "px");
    }

    function updateSubbarStuckState() {
      if (!toolbarEl) return;
      syncStickyMetrics();
      const tbRect = toolbarEl.getBoundingClientRect();
      const tbStuck = tbRect.top <= 1;
      toolbarEl.classList.toggle("is-scrolled", tbStuck);
      let subStuck = false;
      if (subbarEl) {
        const subTop = subbarEl.getBoundingClientRect().top;
        subStuck = tbStuck && subTop <= tbRect.bottom + 1;
        subbarEl.classList.toggle("is-stuck", subStuck);
      }
      toolbarEl.classList.toggle("has-stuck-subbar", subStuck);
    }

    (function initTransView() {
      const seg = document.getElementById("transViewSeg");
      if (seg) {
        seg.addEventListener("click", (e) => {
          const btn = e.target.closest(".trans-btn");
          if (btn) setTransView(btn.getAttribute("data-view"), true);
        });
      }
      const params = new URLSearchParams(window.location.search);
      const urlView = params.get("view");
      let saved = "";
      try { saved = localStorage.getItem("homer_trans_mode") || ""; } catch (_) {}
      setTransView(VALID_VIEWS.includes(urlView) ? urlView : (VALID_VIEWS.includes(saved) ? saved : "murray"), false);
    })();

    updateSubbarStuckState();
    let resizeRaf = 0;
    window.addEventListener("scroll", updateSubbarStuckState, { passive: true });
    window.addEventListener("resize", () => {
      updateSubbarStuckState();
      if (resizeRaf) cancelAnimationFrame(resizeRaf);
      resizeRaf = requestAnimationFrame(updateGreekColumnWidth);
    });
    if (document.fonts && document.fonts.ready) {
      document.fonts.ready.then(() => {
        updateGreekColumnWidth();
        updateSubbarStuckState();
      });
    }
    if (typeof ResizeObserver !== "undefined") {
      const ro = new ResizeObserver(updateSubbarStuckState);
      if (toolbarEl) ro.observe(toolbarEl);
      if (subbarEl) ro.observe(subbarEl);
    }

    /* 본문 내 Greek(Exact/Lemma) + English 번역 검색 + 행번호 점프 */
    (function () {
      const API_LOOKUP_URL = "/morpheus/lookup";
      const DIORISIS_JS_URL = "diorisis_lemmas.js";
      let activeLemmaController = null;
      let diorisisPromise = null;
      let diorisisReverseMap = null;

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
        const k1 = buildNormWithMap(cleanGreekWord(hw), false).norm.trim();
        const k2 = buildNormWithMap(hw, false).norm.trim();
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

      const searchBox = document.getElementById("searchBox");
      const searchForm = document.getElementById("searchForm");
      const searchInput = document.getElementById("docSearchInput");
      const greekModeBtn = document.getElementById("greekModeBtn");
      const searchModeSeg = document.getElementById("searchModeSeg");
      const segButtons = searchModeSeg ? Array.from(searchModeSeg.querySelectorAll(".seg-btn")) : [];
      const docBody = document.querySelector(".document-body");
      const docSearchPanel = document.getElementById("docSearchPanel");
      const docSearchStatus = document.getElementById("docSearchStatus");
      const docHitNav = document.getElementById("docHitNav");
      const docHitCounter = document.getElementById("docHitCounter");
      const docPrevHitBtn = document.getElementById("docPrevHitBtn");
      const docNextHitBtn = document.getElementById("docNextHitBtn");
      const docOptExact = document.getElementById("docOptExact");
      const docOptWord = document.getElementById("docOptWord");
      const docResetSearchBtn = document.getElementById("docResetSearchBtn");
      const docLemmaStrip = document.getElementById("docLemmaStrip");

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

      (function setupHoverHint() {
        const gHint = document.getElementById("greekKeymapHint");
        let hideTimer = null;
        const openHint = () => { clearTimeout(hideTimer); if (searchBox) searchBox.classList.add("hint-open"); };
        const closeSoon = () => { clearTimeout(hideTimer); hideTimer = setTimeout(() => { if (searchBox) searchBox.classList.remove("hint-open"); }, 150); };
        [greekModeBtn, gHint].forEach((el) => {
          if (!el) return;
          el.addEventListener("mouseenter", openHint);
          el.addEventListener("mouseleave", closeSoon);
        });
      })();

      let greekInputEnabled = true;
      let searchMode = "lemma";
      let docExactOpt = false;
      let docWordOpt = false;
      let isComposing = false;
      let debounceTimer = null;
      let activeMarks = [];
      let activeIdx = 0;

      const lemmaApiCache = new Map();
      let currentLemmaGroups = [];
      let currentSelectedLemmaIdx = -1;
      let lastDocQueryRaw = "";
      let currentRenderFn = null;

      function escHtml(s) {
        return String(s || "").replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
      }
      function cleanGreekWord(str) {
        return String(str || "").trim().normalize("NFD").replace(/[\u0304\u0306]/g, "").normalize("NFC");
      }
      function buildNormWithMap(str, isExact) {
        const src = isExact ? str.normalize("NFC") : str;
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

      function syncFilterVis() {
        const isLemma = searchMode === "lemma";
        if (docOptExact) {
          docOptExact.classList.toggle("is-hidden", isLemma || !greekInputEnabled);
          docOptExact.classList.toggle("active", !isLemma && greekInputEnabled && docExactOpt);
        }
        if (docOptWord) {
          docOptWord.classList.toggle("is-hidden", isLemma);
          docOptWord.classList.toggle("active", !isLemma && docWordOpt);
        }
      }

      function updatePlaceholder() {
        if (!searchInput) return;
        if (!greekInputEnabled) searchInput.placeholder = "Search English text or line #...";
        else searchInput.placeholder = searchMode === "lemma" ? "Search by lemma..." : "Search Greek text...";
      }

      function setSearchMode(mode, trigger = true) {
        if (mode === "lemma" && !greekInputEnabled) mode = "exact";
        searchMode = mode === "lemma" ? "lemma" : "exact";
        segButtons.forEach((b) => {
          const act = b.getAttribute("data-mode") === searchMode;
          b.classList.toggle("active", act);
          b.setAttribute("aria-pressed", act ? "true" : "false");
        });
        syncFilterVis();
        updatePlaceholder();
        if (trigger && searchInput && searchInput.value.trim()) {
          clearTimeout(debounceTimer);
          runDocSearch(searchInput.value, { shouldScroll: true });
        }
      }

      function setGreekMode(on) {
        greekInputEnabled = on;
        if (greekModeBtn) {
          greekModeBtn.classList.toggle("active", on);
          greekModeBtn.setAttribute("aria-pressed", on ? "true" : "false");
          greekModeBtn.textContent = on ? "αβγ" : "abc";
        }
        if (searchBox) searchBox.classList.toggle("greek-on", on);
        if (searchModeSeg) {
          searchModeSeg.classList.toggle("is-disabled", !on);
          segButtons.forEach((b) => { b.disabled = !on; });
        }
        if (!on && searchMode === "lemma") setSearchMode("exact", false);
        else { syncFilterVis(); updatePlaceholder(); }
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
        const qFold = buildNormWithMap(cleanQ, false).norm.trim();

        function upsertGroup(hwRaw, posRaw, seedForms = []) {
          const hw = cleanGreekWord(hwRaw);
          if (!hw) return;
          const hwFold = buildNormWithMap(hw, false).norm.trim();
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
          const fKey = buildNormWithMap(g.headword, false).norm.trim();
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
            const norm = buildNormWithMap(f, false).norm.trim();
            if (norm) set.add(norm);
          }
        }
        return set;
      }

      function focusHit(idx, scrollNow) {
        if (!activeMarks.length) return;
        activeMarks.forEach((m) => m.classList.remove("current-hit"));
        activeIdx = (idx + activeMarks.length) % activeMarks.length;
        const target = activeMarks[activeIdx];
        target.classList.add("current-hit");
        if (scrollNow) {
          syncStickyMetrics();
          target.scrollIntoView({ behavior: "smooth", block: "center" });
        }
        if (docHitCounter) docHitCounter.textContent = (activeIdx + 1) + " / " + activeMarks.length;
      }

      function clearSearchHighlights(clearUrl = false) {
        for (const mk of activeMarks) {
          if (mk.parentNode) {
            const p = mk.parentNode;
            p.replaceChild(document.createTextNode(mk.textContent), mk);
            p.normalize();
          }
        }
        activeMarks = [];
        document.querySelectorAll(".verse-row.line-target").forEach((el) => el.classList.remove("line-target"));
        if (docSearchPanel) docSearchPanel.classList.remove("active");
        if (docLemmaStrip) { docLemmaStrip.classList.remove("visible"); docLemmaStrip.innerHTML = ""; }
        if (docHitNav) docHitNav.classList.add("is-hidden");
        updateSubbarStuckState();
        if (clearUrl && window.location.protocol !== "file:") {
          try {
            const u = new URL(window.location.href);
            ["q", "mode", "lemma", "exact", "word"].forEach((k) => u.searchParams.delete(k));
            window.history.replaceState(null, "", u.pathname + u.search + u.hash);
          } catch (_) {}
        }
      }

      const SKIP_SELECTOR = ".line-no, .eng-line-no, .card-badge, .col-inline-label, .tei-del, .tei-note-ref, .eng-note, .crit-br";

      function isHiddenColumn(parent) {
        if (!parent) return false;
        if (currentViewMode === "grc" && parent.closest(".card-col-eng")) return true;
        if (currentViewMode === "murray" && parent.closest(".card-col-eng4")) return true;
        if (currentViewMode === "butler" && parent.closest(".card-col-eng3")) return true;
        return false;
      }

      function highlightMatchesInBody(normQuery, exact, wholeWord, lemmaFormSet) {
        if (!docBody) return [];
        const walker = document.createTreeWalker(docBody, NodeFilter.SHOW_TEXT, {
          acceptNode(node) {
            if (!node.nodeValue || !node.nodeValue.trim()) return NodeFilter.FILTER_REJECT;
            const parent = node.parentElement;
            if (parent && (parent.closest(SKIP_SELECTOR) || isHiddenColumn(parent))) {
              return NodeFilter.FILTER_REJECT;
            }
            return NodeFilter.FILTER_ACCEPT;
          },
        });
        const textNodes = [];
        let n;
        while ((n = walker.nextNode())) textNodes.push(n);

        const marks = [];
        for (const node of textNodes) {
          const { src, norm, map } = buildNormWithMap(node.nodeValue, exact);
          const ranges = [];
          if (lemmaFormSet) {
            let i = 0;
            while (i < norm.length) {
              if (!WORD_CHAR_RE.test(norm[i])) { i++; continue; }
              let j = i + 1;
              while (j < norm.length && WORD_CHAR_RE.test(norm[j])) j++;
              if (lemmaFormSet.has(norm.slice(i, j))) {
                const s = map[i];
                let e = map[j - 1] + 1;
                while (e < src.length && src.charCodeAt(e) >= 0x0300 && src.charCodeAt(e) <= 0x036F) e++;
                ranges.push([s, e]);
              }
              i = j;
            }
          } else {
            let pos = 0;
            while ((pos = norm.indexOf(normQuery, pos)) !== -1) {
              const endPos = pos + normQuery.length;
              if (wholeWord) {
                const lOk = pos === 0 || !WORD_CHAR_RE.test(norm[pos - 1]);
                const rOk = endPos === norm.length || !WORD_CHAR_RE.test(norm[endPos]);
                if (!lOk || !rOk) { pos += 1; continue; }
              }
              const s = map[pos];
              let e = map[endPos - 1] + 1;
              while (e < src.length && src.charCodeAt(e) >= 0x0300 && src.charCodeAt(e) <= 0x036F) e++;
              ranges.push([s, e]);
              pos = endPos;
            }
          }
          if (!ranges.length) continue;
          const frag = document.createDocumentFragment();
          let cur = 0;
          for (const [s, e] of ranges) {
            if (s > cur) frag.appendChild(document.createTextNode(src.slice(cur, s)));
            const mk = document.createElement("mark");
            mk.className = "search-hit";
            mk.textContent = src.slice(s, e);
            frag.appendChild(mk);
            marks.push(mk);
            cur = e;
          }
          if (cur < src.length) frag.appendChild(document.createTextNode(src.slice(cur)));
          node.parentNode.replaceChild(frag, node);
        }
        return marks;
      }

      function renderLemmaChips() {
        if (!docLemmaStrip) return;
        if (searchMode !== "lemma" || !currentLemmaGroups.length) {
          docLemmaStrip.classList.remove("visible");
          docLemmaStrip.innerHTML = "";
          updateSubbarStuckState();
          return;
        }
        const chips = [];
        if (currentLemmaGroups.length > 1) {
          chips.push(
            `<button type="button" class="lemma-chip-btn${currentSelectedLemmaIdx === -1 ? " active" : ""}" data-lemma-idx="-1">All lemmas (${currentLemmaGroups.length})</button>`
          );
        }
        currentLemmaGroups.forEach((g, idx) => {
          const act = (currentLemmaGroups.length === 1 || currentSelectedLemmaIdx === idx) ? " active" : "";
          const posTxt = g.pos ? ` (${escHtml(g.pos)})` : "";
          chips.push(
            `<button type="button" class="lemma-chip-btn${act}" data-lemma-idx="${idx}">` +
              `<span class="chip-grc" lang="grc">${escHtml(g.headword)}</span>` +
              `<span class="chip-meta">${posTxt} · ${g.forms.length} forms</span>` +
            `</button>`
          );
        });
        docLemmaStrip.innerHTML = '<span class="lemma-matches-label">Lemma:</span>' + chips.join("");
        docLemmaStrip.classList.add("visible");
        updateSubbarStuckState();
      }

      async function runDocSearch(rawQuery, options = {}) {
        const trimmed = (rawQuery || "").trim();
        lastDocQueryRaw = trimmed;
        if (typeof options.exact === "boolean") docExactOpt = options.exact;
        if (typeof options.word === "boolean") docWordOpt = options.word;
        const exact = (searchMode === "lemma" || !greekInputEnabled) ? false : docExactOpt;
        const wholeWord = searchMode === "lemma" ? false : docWordOpt;
        const shouldScroll = options.shouldScroll !== false;

        syncFilterVis();
        clearSearchHighlights(false);
        currentLemmaGroups = [];
        currentSelectedLemmaIdx = -1;
        currentRenderFn = null;

        if (!trimmed) {
          const hashId = options.hashId || "";
          if (hashId) {
            const el = document.getElementById(hashId);
            if (el) {
              if (el.classList.contains("verse-row")) el.classList.add("line-target");
              if (shouldScroll) requestAnimationFrame(() => { syncStickyMetrics(); el.scrollIntoView({ behavior: "smooth", block: "center" }); });
            }
          }
          return;
        }

        if (/^\d{1,4}$/.test(trimmed)) {
          const row = document.getElementById("l-" + trimmed);
          if (docSearchPanel) docSearchPanel.classList.add("active");
          if (row) {
            row.classList.add("line-target");
            if (docSearchStatus) {
              docSearchStatus.innerHTML =
                `<span class="status-prefix">Line</span><span class="status-query">${escHtml(trimmed)}</span>`;
            }
            if (shouldScroll) requestAnimationFrame(() => { syncStickyMetrics(); row.scrollIntoView({ behavior: "smooth", block: "center" }); });
          } else if (docSearchStatus) {
            docSearchStatus.innerHTML =
              `<span class="status-prefix">Line</span><span class="status-query">${escHtml(trimmed)}</span>` +
              `<span class="status-sep">—</span><span class="status-empty">Not found in this book</span>`;
          }
          updateSubbarStuckState();
          return;
        }

        if (/[A-Za-z]/.test(trimmed) && !GREEK_LETTER_RE.test(trimmed) && currentViewMode === "grc") {
          setTransView("murray", false);
        }

        const normQuery = buildNormWithMap(trimmed, exact).norm.trim();
        if (normQuery.length < 2) return;

        if (docSearchPanel) {
          docSearchPanel.classList.add("active");
          if (docSearchStatus) {
            docSearchStatus.innerHTML =
              `<span class="status-prefix">Results for</span><span class="status-query" lang="grc">${escHtml(trimmed)}</span>` +
              `<span class="status-sep">—</span><span class="status-empty">Searching...</span>`;
          }
          updateSubbarStuckState();
        }

        let lemmaFallbackNote = "";
        if (searchMode === "lemma" && GREEK_LETTER_RE.test(trimmed)) {
          try {
            const groups = await resolveLemmaGroups(trimmed);
            if (searchInput && searchInput.value.trim() !== trimmed) return;
            if (groups.length > 0) {
              currentLemmaGroups = groups;
              if (options.preferredLemma) {
                const fIdx = groups.findIndex((g) => g.headword === options.preferredLemma);
                if (fIdx >= 0) currentSelectedLemmaIdx = fIdx;
              }
            } else {
              lemmaFallbackNote = "exact match";
            }
          } catch (_) {
            lemmaFallbackNote = "exact match";
          }
        }

        function renderNow(scrollNow) {
          for (const mk of activeMarks) {
            if (mk.parentNode) {
              const p = mk.parentNode;
              p.replaceChild(document.createTextNode(mk.textContent), mk);
              p.normalize();
            }
          }
          activeMarks = [];
          const hasLemma = searchMode === "lemma" && currentLemmaGroups.length > 0;
          const formSet = hasLemma ? buildActiveLemmaFormSet(currentLemmaGroups, currentSelectedLemmaIdx) : null;
          activeMarks = highlightMatchesInBody(normQuery, exact, wholeWord, formSet);
          activeIdx = 0;

          renderLemmaChips();
          const lemmaNoteHtml = hasLemma
            ? (currentLemmaGroups.length === 1 || (currentSelectedLemmaIdx >= 0 && currentLemmaGroups[currentSelectedLemmaIdx])
                ? `<span class="status-lemma-note">(<span class="status-lemma-grc" lang="grc">${escHtml((currentLemmaGroups[currentSelectedLemmaIdx] || currentLemmaGroups[0]).headword)}</span>)</span>`
                : `<span class="status-lemma-note">(${currentLemmaGroups.length} lemmas)</span>`)
            : (lemmaFallbackNote ? `<span class="status-lemma-note">(${escHtml(lemmaFallbackNote)})</span>` : "");

          if (docSearchStatus) {
            docSearchStatus.innerHTML =
              `<span class="status-prefix">Results for</span><span class="status-query" lang="grc">${escHtml(trimmed)}</span>` +
              lemmaNoteHtml + `<span class="status-sep">—</span>` +
              (activeMarks.length
                ? `<span class="status-stats">${activeMarks.length} ${activeMarks.length === 1 ? "hit" : "hits"}</span>`
                : `<span class="status-empty">0 hits</span>`);
          }
          if (docHitNav && docHitCounter) {
            if (activeMarks.length) {
              docHitNav.classList.remove("is-hidden");
              docHitCounter.textContent = "1 / " + activeMarks.length;
              if (docPrevHitBtn) docPrevHitBtn.style.display = activeMarks.length > 1 ? "" : "none";
              if (docNextHitBtn) docNextHitBtn.style.display = activeMarks.length > 1 ? "" : "none";
            } else {
              docHitNav.classList.add("is-hidden");
            }
          }
          updateSubbarStuckState();
          if (activeMarks.length) focusHit(0, scrollNow);
        }

        currentRenderFn = renderNow;
        renderNow(shouldScroll);
      }

      onViewChangeHook = () => {
        if (lastDocQueryRaw && currentRenderFn) {
          currentRenderFn(false);
        }
      };

      if (docLemmaStrip) {
        docLemmaStrip.addEventListener("click", (e) => {
          const btn = e.target.closest(".lemma-chip-btn");
          if (!btn || !currentRenderFn) return;
          const idx = parseInt(btn.getAttribute("data-lemma-idx"), 10);
          if (!Number.isNaN(idx)) { currentSelectedLemmaIdx = idx; currentRenderFn(true); }
        });
      }
      if (docPrevHitBtn) docPrevHitBtn.addEventListener("click", () => focusHit(activeIdx - 1, true));
      if (docNextHitBtn) docNextHitBtn.addEventListener("click", () => focusHit(activeIdx + 1, true));
      if (docOptExact) docOptExact.addEventListener("click", () => {
        docExactOpt = !docExactOpt; syncFilterVis();
        if (searchMode !== "lemma" && lastDocQueryRaw) runDocSearch(lastDocQueryRaw, { shouldScroll: false });
      });
      if (docOptWord) docOptWord.addEventListener("click", () => {
        docWordOpt = !docWordOpt; syncFilterVis();
        if (searchMode !== "lemma" && lastDocQueryRaw) runDocSearch(lastDocQueryRaw, { shouldScroll: false });
      });
      if (docResetSearchBtn) docResetSearchBtn.addEventListener("click", () => {
        if (searchInput) searchInput.value = "";
        lastDocQueryRaw = "";
        clearSearchHighlights(true);
        if (searchInput) searchInput.focus();
      });
      if (searchModeSeg) searchModeSeg.addEventListener("click", (e) => {
        const btn = e.target.closest(".seg-btn");
        if (btn && !btn.disabled) setSearchMode(btn.getAttribute("data-mode"), true);
      });
      if (greekModeBtn) greekModeBtn.addEventListener("click", () => {
        setGreekMode(!greekInputEnabled);
        if (searchInput) searchInput.focus();
      });

      function applyGreekTransform() {
        if (!greekInputEnabled || isComposing || !searchInput || !searchInput.value) return;
        const val = searchInput.value;
        const s0 = typeof searchInput.selectionStart === "number" ? searchInput.selectionStart : val.length;
        const e0 = typeof searchInput.selectionEnd === "number" ? searchInput.selectionEnd : val.length;
        const conv = convertBetaInputWithSelection(val, s0, e0);
        if (conv.text !== val) {
          searchInput.value = conv.text;
          try { searchInput.setSelectionRange(conv.start, conv.end); } catch (_) {}
        }
      }
      if (searchInput) {
        searchInput.addEventListener("compositionstart", () => { isComposing = true; });
        searchInput.addEventListener("compositionend", () => {
          isComposing = false; applyGreekTransform();
          clearTimeout(debounceTimer);
          debounceTimer = setTimeout(() => runDocSearch(searchInput.value, { shouldScroll: true }), 180);
        });
        searchInput.addEventListener("input", () => {
          applyGreekTransform();
          clearTimeout(debounceTimer);
          if (!searchInput.value.trim()) { clearSearchHighlights(true); return; }
          debounceTimer = setTimeout(() => runDocSearch(searchInput.value, { shouldScroll: true }), 180);
        });
        searchInput.addEventListener("keydown", (e) => {
          if (e.key === "Escape") { searchInput.value = ""; clearSearchHighlights(true); }
        });
      }
      if (searchForm) searchForm.addEventListener("submit", (e) => {
        e.preventDefault(); clearTimeout(debounceTimer);
        if (searchInput) runDocSearch(searchInput.value, { shouldScroll: true });
      });

      syncFilterVis();
      const params = new URLSearchParams(window.location.search);
      const initQ = (params.get("q") || "").trim();
      const initMode = params.get("mode");
      const hashId = window.location.hash ? decodeURIComponent(window.location.hash.slice(1)) : "";
      if (initQ && searchInput) {
        if (/[A-Za-z0-9]/.test(initQ) && !GREEK_LETTER_RE.test(initQ)) setGreekMode(false);
        else if (initMode === "exact") setSearchMode("exact", false);
        searchInput.value = initQ;
      }
      runDocSearch(initQ, {
        exact: params.get("exact") === "1",
        word: params.get("word") === "1",
        preferredLemma: (params.get("lemma") || "").trim(),
        hashId,
        shouldScroll: true,
      });
    })();
  </script>
  <script data-goatcounter="https://classicaholic.synology.me/count"
          async src="//classicaholic.synology.me/count.js"></script>
</body>
</html>
"""


def find_work_files(input_dir: Path) -> list[tuple[Path, Path | None, Path | None]]:
    """폴더에서 tlg001 / tlg002의 grc2, eng3, eng4 XML 쌍을 자동 탐색."""
    pairs: list[tuple[Path, Path | None, Path | None]] = []
    for work_id, meta in WORKS_META.items():
        grc_matches = sorted(input_dir.rglob(meta["grc_file"]))
        if not grc_matches:
            continue
        eng3_matches = sorted(input_dir.rglob(meta["eng3_file"]))
        eng4_matches = sorted(input_dir.rglob(meta["eng4_file"]))
        pairs.append((
            grc_matches[0],
            eng3_matches[0] if eng3_matches else None,
            eng4_matches[0] if eng4_matches else None,
        ))
    return pairs


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Homer's Epics TEI XML (그리스어 + A. T. Murray + Samuel Butler) -> 권별 48개 대역 HTML 변환기"
    )
    parser.add_argument(
        "input_path",
        type=Path,
        help="tlg0012 폴더 또는 개별 perseus-grc2.xml 파일 경로",
    )
    parser.add_argument(
        "-o", "--output",
        type=Path,
        default=None,
        help="출력 폴더 (기본값: <입력폴더>/html_output)",
    )
    args = parser.parse_args()

    if not args.input_path.exists():
        raise SystemExit(f"경로를 찾을 수 없습니다: {args.input_path}")

    if args.input_path.is_dir():
        out_dir = args.output or (args.input_path / "html_output")
        work_sets = find_work_files(args.input_path)
        if not work_sets:
            raise SystemExit("tlg0012.tlg001/002.perseus-grc2.xml 파일을 찾지 못했습니다.")
    else:
        out_dir = args.output or (args.input_path.parent / "html_output")
        wid = detect_work_id(args.input_path)
        meta = WORKS_META[wid]
        parent = args.input_path.parent
        e3 = parent / meta["eng3_file"]
        e4 = parent / meta["eng4_file"]
        work_sets = [(args.input_path, e3 if e3.exists() else None, e4 if e4.exists() else None)]

    total_books = 0
    for grc_p, eng3_p, eng4_p in work_sets:
        conv = HomerParallelConverter(grc_p, eng3_p, eng4_p)
        books = conv.convert_all_books(out_dir)
        total_books += len(books)
        total_lines = sum(int(b["lines"]) for b in books)
        trans_info = ", ".join(
            name for name, p in [("A. T. Murray", eng3_p), ("Samuel Butler", eng4_p)] if p
        ) or "Greek only"
        typos = (
            (conv.eng3_parser.dropped_typos_total if conv.eng3_parser else 0)
            + (conv.eng4_parser.dropped_typos_total if conv.eng4_parser else 0)
        )
        print(
            f"[OK] {grc_p.name} -> {len(books)}권 ({total_lines:,}행) | 대역: {trans_info} "
            f"(빈 구간: Murray {conv.empty_eng3_cards} / Butler {conv.empty_eng4_cards}, "
            f"오타 마일스톤 보정: {typos}건)"
        )

    print(f"\n완료: 총 {total_books}개 HTML 생성 -> {out_dir}")


if __name__ == "__main__":
    main()