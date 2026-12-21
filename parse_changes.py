#!/usr/bin/env python3
"""
Автоматический парсер PDF-изменений расписания БФ ПГУПС (bryansk.pgups.ru)
для виджета Scriptable группы БрЭТ-213.

Формирует файл changes.json, совместимый с bret213-oled-widget_2.js.
"""

from __future__ import annotations

import argparse
import io
import json
import os
import re
import sys
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from typing import Dict, List, Optional, Tuple
from urllib.parse import unquote, urljoin, urlparse

import pdfplumber
import requests
from bs4 import BeautifulSoup

# ─── Настройки по умолчанию (можно переопределить переменными окружения) ────
SITE_URL = os.getenv("SITE_URL", "https://bryansk.pgups.ru/")
TARGET_GROUP_KEY = os.getenv("TARGET_GROUP_KEY", "брэт-213")
OUTPUT_PATH = Path(os.getenv("OUTPUT_PATH", "changes.json"))
MAX_SUBPAGES = int(os.getenv("MAX_SUBPAGES", "20"))
MAX_PDFS = int(os.getenv("MAX_PDFS", "30"))
MAX_PDF_BYTES = 15 * 1024 * 1024  # 15 МБ
REQUEST_TIMEOUT = 20

MSK_TZ = timezone(timedelta(hours=3))

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.5",
}

PAGE_KEYWORDS = (
    "распис",
    "измен",
    "замен",
    "учеб",
    "студент",
    "обуч",
    "schedule",
    "change",
    "timetable",
    "raspis",
)

PDF_STRONG_KEYWORDS = (
    "измен",
    "замен",
    "change",
    "izmen",
    "zamen",
    "zamena",
    "izm",
)

PDF_WEAK_KEYWORDS = (
    "распис",
    "schedule",
    "raspis",
    "rasp",
)

PDF_IGNORE_KEYWORDS = (
    "положен",
    "лиценз",
    "договор",
    "конкурс",
    "олимпиад",
    "реферат",
    "политик",
    "приказ",
    "звонк",
    "календарн",
    "экзамен",
    "практик",
    "ваканси",
    "отчет",
    "отчёт",
    "финанс",
    "план ",
    "устав",
    "правил",
)

RU_MONTHS = {
    "январ": 1,
    "феврал": 2,
    "март": 3,
    "апрел": 4,
    "мая": 5,
    "май": 5,
    "мае": 5,
    "июн": 6,
    "июл": 7,
    "август": 8,
    "сентябр": 9,
    "октябр": 10,
    "ноябр": 11,
    "декабр": 12,
}

# Поддержка случайной латиницы в PDF вместо кириллицы
HOMOGLYPHS = str.maketrans({
    "a": "а",
    "b": "в",
    "c": "с",
    "e": "е",
    "h": "н",
    "k": "к",
    "m": "м",
    "o": "о",
    "p": "р",
    "t": "т",
    "x": "х",
    "y": "у",
})

CANCEL_RE = re.compile(
    r"(отмен|снят|не\s+будет|нет\s+пар|нет\s+занят|выходн|свободн|^\s*[—–\-]+\s*$)",
    re.IGNORECASE,
)

NOTE_EXTRACT_RE = re.compile(
    r"\(?\b(\d+(?:[.,]\d+)?\s*(?:час(?:а|ов)?|ч\.?)|пол\s*пары|0[.,]5\s*пары|дист\.?|дистанционно|онлайн)\b\)?",
    re.IGNORECASE,
)

MONTH_ALT = "|".join(sorted(RU_MONTHS.keys(), key=len, reverse=True))
DATE_RU_RE = re.compile(
    rf"(?<!\d)(\d{{1,2}})\s*({MONTH_ALT})[а-яё]*(?:\s*(\d{{4}})(?:\s*г\.?)?)?",
    re.IGNORECASE,
)
DATE_NUM_RE = re.compile(
    r"(?<!\d)(\d{1,2})[.\-_](\d{1,2})(?:[.\-_](\d{2,4}))?(?!\d)"
)


def clean_text(value: Optional[str]) -> str:
    if not value:
        return ""
    text = str(value).replace("\xa0", " ").replace("\r", " ").replace("\n", " ")
    return re.sub(r"\s+", " ", text).strip()


def normalize_group_for_match(value: str) -> str:
    s = clean_text(value).lower().translate(HOMOGLYPHS)
    return re.sub(r"[\s\-–—_/\\.,;]+", "", s)


TARGET_GROUP_NORM = normalize_group_for_match(TARGET_GROUP_KEY)


def group_cell_matches_target(cell_text: str) -> bool:
    if not cell_text:
        return False
    norm_full = normalize_group_for_match(cell_text)
    if norm_full == TARGET_GROUP_NORM:
        return True
    # Проверка списков групп в одной ячейке ("БрЭТ-213, БрЭТ-214" / "БрЭТ-213/214")
    parts = re.split(r"[,;/]+|\s{2,}", clean_text(cell_text))
    for part in parts:
        if normalize_group_for_match(part) == TARGET_GROUP_NORM:
            return True
    # Точное вхождение с границами цифр, чтобы не путать БрЭТ-213 с БрЭТ-2130
    pattern = re.escape(TARGET_GROUP_NORM) + r"(?!\d)"
    return bool(re.search(pattern, norm_full))


def infer_year(month: int, day: int, ref_today: Optional[date] = None) -> int:
    today = ref_today or datetime.now(MSK_TZ).date()
    # Если сейчас декабрь, а в PDF январь — это следующий год; и наоборот
    if today.month >= 11 and month <= 2:
        return today.year + 1
    if today.month <= 2 and month >= 11:
        return today.year - 1
    try:
        date(today.year, month, day)
        return today.year
    except ValueError:
        return today.year


def extract_date_from_text(text: str, ref_today: Optional[date] = None) -> Optional[str]:
    if not text:
        return None
    today = ref_today or datetime.now(MSK_TZ).date()
    min_year = today.year - 1
    max_year = today.year + 1

    # Сначала ищем дату с русским месяцем рядом со словами "на" / "изменения" / "расписание"
    candidates: List[Tuple[int, str]] = []

    for m in DATE_RU_RE.finditer(text):
        day = int(m.group(1))
        month_prefix = m.group(2).lower()
        month = RU_MONTHS.get(month_prefix)
        year_raw = m.group(3)
        if not month or not (1 <= day <= 31):
            continue
        year = int(year_raw) if year_raw else infer_year(month, day, today)
        if not (min_year <= year <= max_year):
            continue
        try:
            d = date(year, month, day)
        except ValueError:
            continue
        ctx_start = max(0, m.start() - 40)
        ctx = text[ctx_start : m.end()].lower()
        score = 10
        if re.search(r"измен|замен|распис|на\s+\d", ctx):
            score += 20
        if year_raw:
            score += 5
        candidates.append((score, d.isoformat()))

    if candidates:
        candidates.sort(key=lambda x: (-x[0], -m_distance_score(x[1], today)))
        return candidates[0][1]

    for m in DATE_NUM_RE.finditer(text):
        day = int(m.group(1))
        month = int(m.group(2))
        year_raw = m.group(3)
        if not (1 <= day <= 31 and 1 <= month <= 12):
            continue
        if year_raw:
            year = int(year_raw)
            if year < 100:
                year += 2000
        else:
            year = infer_year(month, day, today)
        if not (min_year <= year <= max_year):
            continue
        try:
            d = date(year, month, day)
        except ValueError:
            continue
        ctx_start = max(0, m.start() - 35)
        ctx = text[ctx_start : m.end()].lower()
        score = 5
        if re.search(r"измен|замен|распис|на\s+\d", ctx):
            score += 20
        if year_raw:
            score += 5
        candidates.append((score, d.isoformat()))

    if candidates:
        candidates.sort(key=lambda x: (-x[0], -m_distance_score(x[1], today)))
        return candidates[0][1]

    return None


def m_distance_score(iso_date: str, today: date) -> int:
    try:
        d = date.fromisoformat(iso_date)
        return -abs((d - today).days)
    except ValueError:
        return -9999


def parse_pair_numbers(raw_pair: str) -> List[int]:
    text = clean_text(raw_pair).lower()
    if not text:
        return []
    # Диапазон: "1-2", "1–2", "1—2"
    range_match = re.search(r"\b([1-6])\s*[-–—]\s*([1-6])\b", text)
    if range_match:
        a, b = int(range_match.group(1)), int(range_match.group(2))
        if a <= b:
            return list(range(a, b + 1))
    nums = [int(x) for x in re.findall(r"(?<!\d)([1-6])(?!\d)", text)]
    seen = []
    for n in nums:
        if n not in seen:
            seen.append(n)
    return seen


def extract_note_and_clean_subject(subject: str, extra_note: str = "") -> Tuple[str, str]:
    text = clean_text(subject)
    notes: List[str] = []

    def _collect(match: re.Match) -> str:
        val = clean_text(match.group(1)).rstrip(".")
        val = re.sub(r"\s+", " ", val)
        if val and val.lower() not in [n.lower() for n in notes]:
            notes.append(val)
        return " "

    cleaned = NOTE_EXTRACT_RE.sub(_collect, text)
    cleaned = re.sub(r"\(\s*\)", "", cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip(" ,;-–—")

    if extra_note:
        en = clean_text(extra_note)
        if en and en.lower() not in [n.lower() for n in notes]:
            notes.append(en)

    if not cleaned and text:
        cleaned = text

    return cleaned, "; ".join(notes)


def detect_column_map(row: List[str]) -> Optional[Dict[str, int]]:
    joined = [clean_text(c).lower() for c in row]
    mapping: Dict[str, int] = {}
    for idx, cell in enumerate(joined):
        if not cell:
            continue
        if "group" not in mapping and ("групп" in cell or "гр." in cell):
            mapping["group"] = idx
        elif "pair" not in mapping and ("пар" in cell or "урок" in cell or "№ п" in cell):
            mapping["pair"] = idx
        elif "old" not in mapping and ("вместо" in cell or "было" in cell or "по распис" in cell or "стар" in cell):
            mapping["old"] = idx
        elif "new" not in mapping and (
            "замен" in cell or "нов" in cell or "будет" in cell or "дисципл" in cell or "предмет" in cell
        ):
            mapping["new"] = idx
        elif "room" not in mapping and ("ауд" in cell or "каб" in cell or "помещ" in cell):
            mapping["room"] = idx
        elif "note" not in mapping and ("примеч" in cell or "коммент" in cell):
            mapping["note"] = idx

    if "group" in mapping and "pair" in mapping and ("new" in mapping or "old" in mapping):
        return mapping
    return None


def safe_cell(row: List[Optional[str]], idx: Optional[int]) -> str:
    if idx is None or idx < 0 or idx >= len(row):
        return ""
    return clean_text(row[idx])


def parse_pdf_bytes(
    pdf_bytes: bytes,
    source_label: str,
    ref_today: Optional[date] = None,
) -> Tuple[Dict[str, List[dict]], List[str]]:
    """
    Возвращает (changes_by_date, seen_dates):
      changes_by_date: { "2026-12-21": [ {pair, action, oldSubject, newSubject, room, note}, ... ] }
      seen_dates: все даты, обнаруженные в PDF (даже если для БрЭТ-213 изменений нет)
    """
    changes_by_date: Dict[str, List[dict]] = {}
    seen_dates: List[str] = []

    with pdfplumber.open(io.BytesIO(pdf_bytes)) as pdf:
        full_texts = [(page.extract_text() or "") for page in pdf.pages]
        joined_text = "\n".join(full_texts)
        fallback_date = (
            extract_date_from_text(joined_text, ref_today)
            or extract_date_from_text(unquote(source_label), ref_today)
        )

        # По умолчанию 5 столбцов: ГРУППА | ПАРА | ВМЕСТО | ЗАМЕНА | АУД.
        col_map: Dict[str, int] = {"group": 0, "pair": 1, "old": 2, "new": 3, "room": 4}
        current_group = ""
        current_date = fallback_date

        for page_idx, page in enumerate(pdf.pages):
            page_text = full_texts[page_idx]
            page_date = extract_date_from_text(page_text[:600], ref_today) or extract_date_from_text(page_text, ref_today)
            if page_date:
                current_date = page_date
            elif fallback_date:
                current_date = fallback_date

            if current_date and current_date not in seen_dates:
                seen_dates.append(current_date)

            tables = page.extract_tables() or []
            if not tables:
                tables = page.extract_tables({
                    "vertical_strategy": "text",
                    "horizontal_strategy": "text",
                }) or []

            for table in tables:
                for raw_row in table:
                    if not raw_row:
                        continue
                    row = [clean_text(c) for c in raw_row]
                    if not any(row):
                        continue

                    # Может ли внутри таблицы встретиться строка с новой датой ("на 22 декабря 2026")?
                    non_empty = [c for c in row if c]
                    if len(non_empty) == 1:
                        maybe_date = extract_date_from_text(non_empty[0], ref_today)
                        if maybe_date and re.search(r"измен|замен|на\s+\d", non_empty[0], re.IGNORECASE):
                            current_date = maybe_date
                            current_group = ""
                            if current_date not in seen_dates:
                                seen_dates.append(current_date)
                            continue

                    detected = detect_column_map(row)
                    if detected:
                        col_map = detected
                        current_group = ""
                        continue

                    if not current_date:
                        continue

                    # Поддержка таблиц со столбцом "№" перед группой, если заголовок не распознан
                    eff_map = col_map
                    if (
                        len(row) >= 6
                        and "note" not in col_map
                        and re.fullmatch(r"\d+\.?", row[0])
                        and not group_cell_matches_target(row[0])
                    ):
                        eff_map = {"group": 1, "pair": 2, "old": 3, "new": 4, "room": 5}

                    group_cell = safe_cell(row, eff_map.get("group"))
                    if group_cell:
                        current_group = group_cell

                    if not group_cell_matches_target(current_group):
                        continue

                    pair_cell = safe_cell(row, eff_map.get("pair"))
                    pairs = parse_pair_numbers(pair_cell)
                    if not pairs:
                        continue

                    old_raw = safe_cell(row, eff_map.get("old"))
                    new_raw = safe_cell(row, eff_map.get("new"))
                    room_raw = safe_cell(row, eff_map.get("room"))
                    note_col_raw = safe_cell(row, eff_map.get("note"))

                    if not old_raw and not new_raw:
                        continue

                    is_cancel = bool(CANCEL_RE.search(new_raw)) if new_raw else bool(CANCEL_RE.search(note_col_raw))
                    action = "cancel" if is_cancel else "replace"

                    old_subj, old_note = extract_note_and_clean_subject(old_raw)
                    if is_cancel:
                        new_subj, note = "", clean_text(note_col_raw or old_note)
                    else:
                        new_subj, note = extract_note_and_clean_subject(new_raw, note_col_raw or old_note)

                    bucket = changes_by_date.setdefault(current_date, [])
                    for pair_num in pairs:
                        entry = {
                            "pair": pair_num,
                            "action": action,
                            "oldSubject": old_subj,
                            "newSubject": new_subj if not is_cancel else "",
                            "room": clean_text(room_raw),
                            "note": note,
                        }
                        if entry not in bucket:
                            bucket.append(entry)

    # Сортируем записи по номеру пары
    for iso_date in changes_by_date:
        changes_by_date[iso_date].sort(key=lambda x: x["pair"])

    return changes_by_date, seen_dates


def is_same_domain(url: str, base_netloc: str) -> bool:
    parsed = urlparse(url)
    return parsed.scheme in ("http", "https") and parsed.netloc.lower() == base_netloc.lower()


def classify_pdf_link(url: str, link_text: str) -> int:
    """Возвращает релевантность PDF (0 — пропустить, выше — важнее)."""
    decoded_url = unquote(url).lower()
    haystack = f"{decoded_url} {clean_text(link_text).lower()}"

    if any(bad in haystack for bad in PDF_IGNORE_KEYWORDS):
        # Не отбрасываем, если явно указано "изменение"/"замена"
        if not any(kw in haystack for kw in PDF_STRONG_KEYWORDS):
            return 0

    score = 0
    if any(kw in haystack for kw in PDF_STRONG_KEYWORDS):
        score += 10
    if any(kw in haystack for kw in PDF_WEAK_KEYWORDS):
        score += 4
    if DATE_RU_RE.search(haystack) or DATE_NUM_RE.search(decoded_url):
        score += 3
    return score


def discover_pdf_links(session: requests.Session, start_url: str) -> Tuple[List[str], int]:
    """Обходит главную страницу и профильные подстраницы БФ ПГУПС. Возвращает (pdf_urls, pages_ok)."""
    base_netloc = urlparse(start_url).netloc
    visited = set()
    queue = [start_url]
    pdf_scores: Dict[str, int] = {}
    pages_ok = 0

    while queue and len(visited) < MAX_SUBPAGES:
        url = queue.pop(0)
        if url in visited:
            continue
        visited.add(url)

        try:
            resp = session.get(url, timeout=REQUEST_TIMEOUT)
            resp.raise_for_status()
            resp.encoding = resp.apparent_encoding or resp.encoding or "utf-8"
            pages_ok += 1
        except Exception as exc:
            print(f"[warn] Не удалось загрузить страницу {url}: {exc}")
            continue

        soup = BeautifulSoup(resp.text, "html.parser")
        for a in soup.find_all("a", href=True):
            raw_href = a["href"].strip()
            if not raw_href or raw_href.startswith(("#", "mailto:", "tel:", "javascript:")):
                continue
            full_url = urljoin(url, raw_href).split("#", 1)[0]
            if not is_same_domain(full_url, base_netloc):
                continue

            link_text = clean_text(a.get_text(" ", strip=True))
            # Добавляем контекст родителя, если текст ссылки ("Скачать") слишком короткий
            if len(link_text) < 10:
                container = a.find_parent(["tr", "li", "p", "div"])
                if container is not None:
                    link_text = f"{link_text} {clean_text(container.get_text(' ', strip=True))[:160]}"

            path_lower = urlparse(full_url).path.lower()
            if path_lower.endswith(".pdf") or ".pdf?" in full_url.lower():
                score = classify_pdf_link(full_url, link_text)
                if score > 0:
                    prev = pdf_scores.get(full_url, 0)
                    if score > prev:
                        pdf_scores[full_url] = score
            elif len(visited) + len(queue) < MAX_SUBPAGES * 2:
                check_str = f"{unquote(full_url).lower()} {link_text.lower()}"
                if any(kw in check_str for kw in PAGE_KEYWORDS) and full_url not in visited and full_url not in queue:
                    # Пропускаем явные бинарные ссылки
                    if not re.search(r"\.(docx?|xlsx?|pptx?|zip|rar|jpe?g|png|gif|mp4)$", path_lower):
                        queue.append(full_url)

    ordered = [u for u, _ in sorted(pdf_scores.items(), key=lambda kv: -kv[1])]
    return ordered[:MAX_PDFS], pages_ok


def download_pdf(session: requests.Session, url: str) -> Optional[bytes]:
    try:
        with session.get(url, timeout=REQUEST_TIMEOUT, stream=True) as resp:
            resp.raise_for_status()
            ctype = (resp.headers.get("Content-Type") or "").lower()
            if "html" in ctype and "pdf" not in ctype:
                print(f"[skip] Ожидался PDF, пришёл HTML: {url}")
                return None
            chunks = []
            total = 0
            for chunk in resp.iter_content(chunk_size=65536):
                if not chunk:
                    continue
                total += len(chunk)
                if total > MAX_PDF_BYTES:
                    print(f"[skip] Слишком большой файл (>15 МБ): {url}")
                    return None
                chunks.append(chunk)
            data = b"".join(chunks)
            if not data.startswith(b"%PDF"):
                print(f"[skip] Файл не похож на PDF: {url}")
                return None
            return data
    except Exception as exc:
        print(f"[warn] Ошибка скачивания PDF {url}: {exc}")
        return None


def build_payload(
    all_changes: Dict[str, List[dict]],
    sources: Dict[str, str],
) -> dict:
    sorted_dates = sorted(all_changes.keys())
    return {
        "updatedAt": datetime.now(MSK_TZ).isoformat(timespec="seconds"),
        "availableDates": sorted_dates,
        "sources": {d: sources[d] for d in sorted_dates if d in sources},
        "changes": {
            d: {TARGET_GROUP_KEY: all_changes[d]}
            for d in sorted_dates
        },
    }


def write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Парсер PDF-изменений расписания БрЭТ-213")
    parser.add_argument("--url", default=SITE_URL, help="Базовый URL сайта (по умолчанию bryansk.pgups.ru)")
    parser.add_argument("--output", default=str(OUTPUT_PATH), help="Путь к выходному changes.json")
    parser.add_argument("--pdf", action="append", default=[], help="Локальный PDF-файл для теста (можно несколько)")
    parser.add_argument("--dry-run", action="store_true", help="Не сохранять файл, только вывести JSON")
    args = parser.parse_args()

    out_path = Path(args.output)
    all_changes: Dict[str, List[dict]] = {}
    sources: Dict[str, str] = {}

    if args.pdf:
        print(f"[info] Локальный режим: проверяю {len(args.pdf)} PDF")
        for pdf_file in args.pdf:
            p = Path(pdf_file)
            if not p.exists():
                print(f"[error] Файл не найден: {p}")
                return 1
            parsed, seen_dates = parse_pdf_bytes(p.read_bytes(), p.name)
            for d in seen_dates:
                all_changes.setdefault(d, [])
                sources.setdefault(d, str(p))
            for d, items in parsed.items():
                bucket = all_changes.setdefault(d, [])
                for item in items:
                    if item not in bucket:
                        bucket.append(item)
                bucket.sort(key=lambda x: x["pair"])
                sources[d] = str(p)
        payload = build_payload(all_changes, sources)
    else:
        session = requests.Session()
        session.headers.update(HEADERS)

        env_pdf_urls = [u.strip() for u in os.getenv("PDF_URLS", "").split(",") if u.strip()]
        if env_pdf_urls:
            pdf_urls = env_pdf_urls
            pages_ok = 1
            print(f"[info] Использую прямые ссылки из PDF_URLS: {len(pdf_urls)}")
        else:
            print(f"[info] Сканирую {args.url} ...")
            pdf_urls, pages_ok = discover_pdf_links(session, args.url)
            print(f"[info] Проверено страниц: {pages_ok}, найдено PDF-кандидатов: {len(pdf_urls)}")

        if pages_ok == 0:
            msg = "Сайт недоступен — сохраняю предыдущий changes.json без изменений."
            print(f"::warning::{msg}")
            if out_path.exists():
                return 0
            # Первый запуск: создаём пустой валидный JSON, чтобы Raw-ссылка не давала 404
            payload = build_payload({}, {})
        else:
            pdf_ok = 0
            for url in pdf_urls:
                data = download_pdf(session, url)
                if not data:
                    continue
                pdf_ok += 1
                try:
                    parsed, seen_dates = parse_pdf_bytes(data, url)
                except Exception as exc:
                    print(f"[warn] Не удалось разобрать PDF {url}: {exc}")
                    continue

                if seen_dates:
                    print(f"[ok] {url} -> даты: {', '.join(seen_dates)}, записей для {TARGET_GROUP_KEY}: {sum(len(v) for v in parsed.values())}")
                else:
                    print(f"[info] {url} -> дата не распознана")

                for d in seen_dates:
                    all_changes.setdefault(d, [])
                    sources.setdefault(d, url)
                for d, items in parsed.items():
                    bucket = all_changes.setdefault(d, [])
                    for item in items:
                        if item not in bucket:
                            bucket.append(item)
                    bucket.sort(key=lambda x: x["pair"])
                    sources[d] = url

            if pdf_urls and pdf_ok == 0 and out_path.exists():
                print("::warning::PDF найдены, но ни один не удалось скачать — оставляю прошлый changes.json.")
                return 0

            payload = build_payload(all_changes, sources)

    if args.dry_run:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0

    write_json(out_path, payload)
    total_items = sum(len(v) for v in all_changes.values())
    print(f"[done] Сохранено в {out_path}: дат={len(payload['availableDates'])}, изменений={total_items}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
