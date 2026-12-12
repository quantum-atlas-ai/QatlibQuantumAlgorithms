"""List a numbered batch or reproduce its frozen arXiv PDF bytes."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
CLI = "qatlas"
CLI_VERSION = "0.34.0"
ARXIV = re.compile(r"(?:[a-z.-]+/\d{7}|\d{4}\.\d{4,5})")
HEX256 = re.compile(r"[0-9a-f]{64}")


def read(name):
    return json.loads((ROOT / "workflow" / name).read_text())


def validate():
    intake = read("intake.json")
    roster = read("batch-roster.json")
    rows = intake["papers"]
    if len(rows) != intake["works"]:
        raise ValueError("Intake count differs from the frozen manifest")
    by_field = defaultdict(list)
    by_batch = defaultdict(list)
    for row in rows:
        if not ARXIV.fullmatch(row["arxiv_id"]) or not re.fullmatch(r"qa_[a-z0-9]+", row["qatlas_id"]):
            raise ValueError(f"Invalid paper identity {row}")
        by_field[row["assigned_field"]].append(row["field_ordinal"])
        by_batch[row["completion_batch"]].append(row)
    for key in ("arxiv_id", "qatlas_id"):
        if len({r[key] for r in rows}) != len(rows):
            raise ValueError(f"Duplicate {key} in intake")
    if Counter({k: len(v) for k, v in by_field.items()}) != Counter(intake["fields"]):
        raise ValueError("Field counts differ from the frozen manifest")
    if any(sorted(positions) != list(range(1, len(positions) + 1)) for positions in by_field.values()):
        raise ValueError("Each field must retain consecutive original ordinals")
    batches = intake["batches"]
    if list(by_batch) != list(range(1, intake["final_batch"])) or len(batches) != len(by_batch):
        raise ValueError("Paper batch numbers are not consecutive")
    for batch, members in zip(batches, by_batch.values()):
        if not 1 <= len(members) <= 8 or any(r["assigned_field"] != batch["field"] for r in members):
            raise ValueError(f"Mixed or invalid batch {batch['number']}")
        if batch["number"] != members[0]["completion_batch"] or batch["ordinals"] != [r["field_ordinal"] for r in members]:
            raise ValueError(f"Roster positions differ for batch {batch['number']}")
    locked_by_batch = defaultdict(list)
    registered = {r["arxiv_id"]: r for r in rows}
    locks = roster["papers"]
    if len({r["arxiv_id"] for r in locks}) != len(locks) or len({r["paper_id"] for r in locks}) != len(locks):
        raise ValueError("Duplicate frozen paper or Paper ID")
    for row in locks:
        key = row["arxiv_id"]
        version = row["source_version"]
        if not re.fullmatch(re.escape(key) + r"v[1-9]\d*", version):
            raise ValueError(f"Missing or incorrect version for {key}")
        if row["source_url"] != f"https://arxiv.org/pdf/{version}" or not HEX256.fullmatch(row["source_pdf_sha256"]):
            raise ValueError(f"Invalid source lock for {key}")
        listing = registered[key]
        expected = (listing["completion_batch"], listing["assigned_field"], listing["field_ordinal"], listing["qatlas_id"])
        if (row["batch"], row["field"], row["field_ordinal"], row["qatlas_id"]) != expected:
            raise ValueError(f"Selected paper disagrees with frozen intake: {key}")
        if not row["locator"].strip() or not row["target"].strip():
            raise ValueError(f"Missing proof-reading target for {key}")
        locked_by_batch[row["batch"]].append(row)
    for batch, entries in locked_by_batch.items():
        if {r["arxiv_id"] for r in entries} != {r["arxiv_id"] for r in by_batch[batch]}:
            raise ValueError(f"Partially populated frozen batch {batch}")
        if [r["read_order"] for r in entries] != list(range(1, len(entries) + 1)):
            raise ValueError(f"Frozen batch {batch} breaks the reading order")
    return intake, by_batch, locked_by_batch


def digest(path):
    if not path.is_file():
        return ""
    data = path.read_bytes()
    return hashlib.sha256(data).hexdigest() if data.startswith(b"%PDF-") else ""


def download(paper, directory):
    version = paper["source_version"]
    filename = version.replace("/", "__") + ".pdf"
    target = directory / filename
    locked = paper["source_pdf_sha256"]
    if digest(target) == locked:
        return "verified cache"
    with tempfile.TemporaryDirectory(prefix="paper-", dir=directory) as temporary:
        root = Path(temporary)
        try:
            parsed = subprocess.run([CLI, "parser", version, "-o", root], capture_output=True, text=True, timeout=45)
            parser_state = f"parser exit {parsed.returncode}"
        except subprocess.TimeoutExpired:
            parser_state = "parser timed out"
        matches = [p for p in root.rglob("*.pdf") if digest(p) == locked]
        if len(matches) == 1:
            matches[0].replace(target)
            return "qatlas parser"
        fallback = root / "fixed-source.pdf"
        request = Request(paper["source_url"], headers={"User-Agent": "Qatlib domain source verification"})
        try:
            with urlopen(request, timeout=45) as response, fallback.open("wb") as handle:
                shutil.copyfileobj(response, handle)
        except OSError as error:
            raise ValueError(f"{version}: {parser_state}; fixed PDF request failed: {error}") from error
        actual = digest(fallback)
        if actual != locked:
            raise ValueError(f"{version}: expected SHA-256 {locked}, received {actual or 'invalid PDF'}")
        fallback.replace(target)
        return "fixed arXiv URL"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--download", type=Path, metavar="DIRECTORY")
    parser.add_argument("--batch", type=int, default=1)
    args = parser.parse_args()
    try:
        intake, batches, locked = validate()
        if args.check:
            print(f"INTAKE_OK works={intake['works']} batches={len(batches)} frozen={sum(map(len, locked.values()))}")
            return
        rows = locked.get(args.batch)
        if args.batch not in batches:
            parser.error(f"unknown paper batch {args.batch}")
        if args.list:
            if rows is None:
                for r in batches[args.batch]:
                    print(f'{r["assigned_field"]} #{r["field_ordinal"]}\t{r["arxiv_id"]}\t{r["title"]}\tversion pending')
            else:
                for r in rows:
                    print(f'{r["field"]} #{r["field_ordinal"]}\t{r["paper_id"]}\t{r["source_version"]}\t'
                          f'{r["qatlas_id"]}\t{r["source_pdf_sha256"]}\t{r["title"]}')
            return
        if rows is None:
            parser.error(f"batch {args.batch} has no frozen source versions")
        if subprocess.check_output([CLI, "--version"], text=True).strip() != f"{CLI} {CLI_VERSION}":
            parser.error(f"install qatlas-cli=={CLI_VERSION}")
        args.download.mkdir(parents=True, exist_ok=True)
        failures = []
        for row in rows:
            try:
                method = download(row, args.download)
                print(f'{row["source_version"]}\t{row["source_pdf_sha256"]}\t{method}', flush=True)
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                failures.append(str(error))
        if failures:
            parser.exit(1, "\n".join(failures) + "\n")
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
