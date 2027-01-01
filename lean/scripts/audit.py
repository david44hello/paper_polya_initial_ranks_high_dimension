#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the kernel dependencies of declarations in CLAIM_MAP.tsv."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
CHALLENGE = "RegistryChallenge.lean"
OPEN_GOAL = re.compile(r":= by sorry$", re.MULTILINE)
LEXEME = re.compile(r'''--[^\n]*|/-|'(?:\\.|[^'\\\n])'|"(?:\\.|[^"\\])*"''', re.DOTALL)
DELIMITER = re.compile(r"/-|-/")
IDENT = r"[^\W\d][\w']*"
NAME = re.compile(rf"{IDENT}(?:\.{IDENT})*")
REPORT = re.compile(
    rf"^'({NAME.pattern})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)


def fail_walk(error):
    raise error


def comment_end(source, start):
    """Lean block comments nest, even in documentation."""
    depth = 1
    for match in DELIMITER.finditer(source, start):
        depth += 1 if match.group() == "/-" else -1
        if not depth:
            return match.end()
    raise ValueError("Unterminated block comment")


def lean_code(source):
    """Mask comments and string/character literals, preserving line numbers and token breaks."""
    chunks = []
    start = 0
    while match := LEXEME.search(source, start):
        chunks.append(source[start:match.start()])
        start = comment_end(source, match.end()) if match.group() == "/-" else match.end()
        chunks.append(" " + "\n" * source.count("\n", match.start(), start))
    chunks.append(source[start:])
    return "".join(chunks)


def without_open_goals(source, expected):
    """Remove the open goals of the challenge. There must be exactly one for each compared theorem."""
    found = len(OPEN_GOAL.findall(source))
    if found != expected:
        raise ValueError(f"{CHALLENGE}: expected {expected} open goals, found {found}")
    return OPEN_GOAL.sub("", source)


def scan_sources():
    """Scan Lean code throughout the project, including vendored sources."""
    violations = []
    for folder, dirs, files in os.walk(ROOT, onerror=fail_walk):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake", "versions"})
        for filename in sorted(files):
            if not filename.endswith(".lean"):
                continue
            path = Path(folder) / filename
            rel = path.relative_to(ROOT).as_posix()
            source = lean_code(path.read_text(encoding="utf-8"))
            if rel == CHALLENGE:
                names = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))["theorem_names"]
                source = without_open_goals(source, len(names))
            for match in FORBIDDEN.finditer(source):
                line = source.count("\n", 0, match.start()) + 1
                violations.append(f"{rel}:{line}: {match.group()}")
    if violations:
        raise ValueError("Forbidden Lean source constructs:\n" + "\n".join(violations))


def read_claims():
    locations = {}
    mapped = unmapped = 0
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", strict=True)
        header = next(rows, [])
        if header.count("lean_declaration") != 1:
            raise ValueError("CLAIM_MAP.tsv must have exactly one lean_declaration column")
        column = header.index("lean_declaration")
        for row in rows:
            if not row:
                continue
            if len(row) != len(header):
                raise ValueError(f"CLAIM_MAP.tsv:{rows.line_num}: expected {len(header)} fields")
            cell = row[column].strip()
            if not cell:
                unmapped += 1
                continue
            for item in cell.split(";"):
                name = item.strip()
                if not NAME.fullmatch(name):
                    raise ValueError(f"CLAIM_MAP.tsv:{rows.line_num}: invalid declaration {name!r}")
                locations.setdefault(name, set()).add(rows.line_num)
            mapped += 1
    compared = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))["theorem_names"]
    if (not compared or unmapped or mapped != len(compared) or list(locations) != compared
            or any(len(rows) != 1 for rows in locations.values())):
        raise ValueError("CLAIM_MAP.tsv must list each compared theorem once, in comparison order")
    return locations, mapped, unmapped


def probe(names):
    subprocess.run(["lake", "--no-cache", "build"], cwd=ROOT, stdout=sys.stderr, check=True)
    run = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         encoding="utf-8")
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    return parse_reports(names, run.stdout)


def parse_reports(names, output):
    reports = {}
    for match in REPORT.finditer(output):
        name, listing = match.groups()
        if name in reports:
            raise ValueError(f"Duplicate axiom report for {name}")
        axioms = {a.strip() for a in listing.split(",")} if listing else set()
        extra = axioms - PERMITTED
        if extra:
            raise ValueError(f"{name} has unapproved dependencies: {', '.join(sorted(extra))}")
        reports[name] = sorted(axioms)
    expected = set(names)
    if reports.keys() != expected:
        raise ValueError(f"Axiom reports differ from CLAIM_MAP.tsv: missing {sorted(expected - reports.keys())}, "
                         f"unexpected {sorted(reports.keys() - expected)}")
    return reports


def markdown(reports, locations, mapped, unmapped):
    lines = ["# Kernel axiom audit", "",
             f"Lean reported dependencies for {len(reports)} distinct declarations in "
             f"{mapped} mapped rows of CLAIM_MAP.tsv. Rows without a declaration: {unmapped}.", "",
             "The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. "
             "CLAIM_MAP.tsv describes the scope of each statement.", "",
             "| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |", "| --- | --- | --- |"]
    for name, axioms in sorted(reports.items()):
        uses = ", ".join(f"`{a}`" for a in axioms) or "None"
        references = ", ".join(str(n) for n in sorted(locations[name]))
        lines.append(f"| `{name}` | {references} | {uses} |")
    return "\n".join(lines) + "\n"


def self_test():
    sample = '-- admit\n/- " /- sorry -/ axiom -/\n#check "a \\" sorry /-"\n'
    masked = lean_code(sample + "example : True := by /- ... -/ sorry\n")
    hits = list(FORBIDDEN.finditer(masked))
    if len(hits) != 1 or hits[0].group() != "sorry" or masked.count("\n", 0, hits[0].start()) != 3:
        raise ValueError("Comment, literal or line-number handling failed")
    if not FORBIDDEN.search(lean_code("by decide /- gap -/ +native")):
        raise ValueError("Missed a forbidden command split by a comment")
    names = ["PolyaHighDim.demo"]
    probe_text = "'PolyaHighDim.demo' depends on axioms: [propext,\n Quot.sound]"
    if parse_reports(names, probe_text) != {names[0]: ["Quot.sound", "propext"]}:
        raise ValueError("Wrapped axiom report failed")
    for broken in ("", probe_text.replace("propext", "sorryAx"), probe_text + "\n" + probe_text):
        try:
            parse_reports(names, broken)
        except ValueError:
            continue
        raise ValueError("Accepted an invalid report")
    goal = "theorem demo : True := by sorry\n"
    if FORBIDDEN.search(without_open_goals(goal, 1)) or not FORBIDDEN.search(without_open_goals(goal + "axiom bad : True", 1)):
        raise ValueError("Challenge scan failed")
    try:
        without_open_goals(goal + goal, 1)
    except ValueError:
        pass
    else:
        raise ValueError("Accepted an extra open goal")
    print("PASS Axiom report and challenge scan controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--scan", action="store_true", help="check sources and claim-map format before building")
    modes.add_argument("--markdown", action="store_true", help="print the verified audit as Markdown")
    modes.add_argument("--test", action="store_true", help="check the report parser and the scan of the challenge")
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    locations, mapped, unmapped = read_claims()
    if args.scan:
        scan_sources()
        print("PASS Source scan and claim-map format.")
        return
    report = markdown(probe(sorted(locations)), locations, mapped, unmapped)
    if args.markdown:
        sys.stdout.write(report)
        return
    print(f"Audited {len(locations)} distinct declarations across {mapped} mapped rows ({unmapped} unmapped).")
    print("PASS All audited declarations use only permitted Lean axioms.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, csv.Error, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")
