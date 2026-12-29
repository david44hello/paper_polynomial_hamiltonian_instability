#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Build Elliptic and check the statements listed in CLAIM_MAP.tsv.

Generate the public probe with --print-axioms > PrintAxioms.lean.
Generate the dependency table with --markdown > AUDIT.md.
Both outputs can be reproduced without modifying the proof sources.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STATEMENTS = Path("Elliptic/Paper/Statements.lean")
PROBE = Path("PrintAxioms.lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axioms?|native_decide|unsafe|implemented_by|extern|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler)\b"
    r"|\bdecide\s+\+native\b"
)
NAME = r"Elliptic\.Paper\.[^\W\d][\w']*"
REPORT = re.compile(
    rf"^'({NAME})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)
# The probe has no open namespaces. Lean can print the abbreviation EFK
# or its underlying proposition BNF.External.
INPUTS = {
    "EFK": r"(?:EFK|BNF\.External)",
    "Moser": r"Moser\.External",
}
STATUSES = {
    "PROVED": (),
    "PROVED GIVEN EFK Theorem 1.4": ("EFK",),
    "PROVED GIVEN Legoll–Luskin–Moeckel Theorem 3.1": ("Moser",),
    "PROVED GIVEN EFK": ("EFK",),
    "PROVED GIVEN Moser": ("Moser",),
    "PROVED GIVEN EFK and Moser": ("EFK", "Moser"),
}


def read_claims():
    """One tab-separated row per public theorem, with optional additional columns."""
    lines = Path("CLAIM_MAP.tsv").read_text(encoding="utf-8-sig").splitlines()
    header = lines[0].split("\t") if lines else []
    aliases = {"paper_claim": "paper", "lean_declaration": "declaration", "scope_class": "status"}
    header = [aliases.get(col, col) for col in header]
    required = {"paper", "declaration", "status"}
    if len(header) != len(set(header)) or not required.issubset(header):
        raise ValueError("CLAIM_MAP.tsv needs unique columns including paper, declaration and status")
    claims = {}
    for number, line in enumerate(lines[1:], 2):
        if not line.strip():
            continue
        fields = [s.strip() for s in line.split("\t")]
        if len(fields) != len(header):
            raise ValueError(f"CLAIM_MAP.tsv:{number}: expected {len(header)} columns")
        row = dict(zip(header, fields))
        name = row["declaration"]
        if not row["paper"] or not re.fullmatch(NAME, name) or name in claims:
            raise ValueError(f"CLAIM_MAP.tsv:{number}: missing label, invalid or repeated theorem {name!r}")
        if row.get("comparator", "yes") not in {"yes", "no"}:
            raise ValueError(f"CLAIM_MAP.tsv:{number}: comparator must be yes or no")
        if row["status"] not in STATUSES:
            raise ValueError(f"CLAIM_MAP.tsv:{number}: invalid status for {name}")
        claims[name] = row
    if not claims:
        raise ValueError("CLAIM_MAP.tsv contains no statements")
    return claims


def lean_code(source):
    """Remove comments and string literals when finding declaration headers."""
    token = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"')
    block = re.compile(r'/-|-/')
    result = []
    depth = start = 0
    while match := (block if depth else token).search(source, start):
        if not depth:
            result.extend([source[start:match.start()], " "])
        depth += (match[0] == "/-") - (match[0] == "-/")
        start = match.end()
    if depth:
        raise ValueError("unclosed Lean comment")
    return "".join(result) + source[start:]


def check_declarations(path, code, claims, expected):
    """Check the explicit Paper declarations and the two named input types."""
    declarations = list(re.finditer(r"(?m)^[ \t]*(?:@\[[^\n]*?\]\s+)?(?:public\s+)?"
                                    r"(?:theorem|lemma)\s+([\w.']+)", code))
    names = [m[1] if "." in m[1] else "Elliptic.Paper." + m[1] for m in declarations]
    if sorted(names) != sorted(expected):
        raise ValueError(f"{path}: repeated or unmatched declarations, "
                         f"unmapped {sorted(set(names) - set(expected))}, "
                         f"missing {sorted(set(expected) - set(names))}")
    for i, (name, match) in enumerate(zip(names, declarations)):
        end = declarations[i + 1].start() if i + 1 < len(names) else len(code)
        statement = code[match.end():end]
        if path != STATEMENTS and len(re.findall(r":=\s*(?:by\s+)?sorry\b", statement)) != 1:
            raise ValueError(f"{path}: expected one open proof for {name}")
        header = statement.split(":=", 1)[0]
        inputs = tuple(label for label, pattern in INPUTS.items()
                       if re.search(rf":\s*(?:Elliptic\.)?{pattern}\s*\)", header))
        if inputs != STATUSES[claims[name]["status"]]:
            raise ValueError(f"{path}: explicit inputs for {name} disagree with CLAIM_MAP.tsv")


def scan_sources(claims):
    compared = [name for name, row in claims.items() if row.get("comparator", "yes") == "yes"]
    config = Path("comparator.json")
    challenge = Path("RegistryChallenge.lean")
    data = json.loads(config.read_bytes()) if config.exists() else {}
    if config.exists():
        if sorted(data["theorem_names"]) != sorted(compared) or not compared:
            raise ValueError("comparator.json theorem_names disagree with CLAIM_MAP.tsv")
        if set(data.get("permitted_axioms", [])) - STANDARD:
            raise ValueError("unexpected permitted_axioms in comparator.json")
        if "enable_nanoda" in data:
            raise ValueError("remove enable_nanoda for Lean 4.37.1")
        if data["solution_module"] == "RegistrySolution" and not Path("RegistrySolution.lean").is_file():
            raise ValueError("missing RegistrySolution.lean")
    if challenge.is_file() != (data.get("challenge_module") == "RegistryChallenge"):
        raise ValueError("RegistryChallenge.lean and comparator.json must agree")

    def fail(error):
        raise error

    for directory, dirs, files in os.walk(".", onerror=fail):
        dirs[:] = sorted(d for d in dirs if d not in {".lake", ".git"})
        for filename in sorted(files):
            if not filename.endswith(".lean"):
                continue
            path = Path(directory, filename)
            source = path.read_text(encoding="utf-8")
            code = lean_code(source)
            if not re.match(r"\s*module\b", code):
                raise ValueError(f"{path}: missing module header")
            if path == STATEMENTS:
                check_declarations(path, code, claims, claims)
            # Only the comparison challenge may have open proof bodies.
            if path == challenge:
                check_declarations(path, code, claims, compared)
                if len(re.findall(r"\bsorry\b", source)) != len(compared):
                    raise ValueError(f"{path}: expected one open proof per compared theorem")
                source = re.sub(r"\bsorry\b", " ", source)
            if path == PROBE:
                source = re.sub(rf"(?m)^[ \t]*#print\s+axioms\s+{NAME}[ \t]*$", "", source)
            if hit := FORBIDDEN.search(source):
                line = source.count("\n", 0, hit.start()) + 1
                raise ValueError(f"{path}:{line}: forbidden construct {hit[0]}")
    if not STATEMENTS.is_file():
        raise ValueError(f"missing {STATEMENTS}")
    if not PROBE.is_file():
        raise ValueError("generate PrintAxioms.lean with python3 scripts/audit.py --print-axioms")
    contents = PROBE.read_text(encoding="utf-8")
    for names in (list(claims), compared):
        if names and contents == probe(names):
            return names
    raise ValueError("PrintAxioms.lean differs from python3 scripts/audit.py --print-axioms")


def probe(names):
    lines = ["module", "-- Copyright (C) Dave Goel 2026--now. See LICENSE.",
             "import Elliptic.Paper.Statements", ""]
    for name in names:
        lines.extend([f"#check @{name}", f"#print axioms {name}"])
    return "\n".join(lines) + "\n"


def parse_reports(output, claims):
    results = {}
    start = 0
    for match in REPORT.finditer(output):
        name, listing = match.groups()
        if name not in claims or name in results:
            raise ValueError(f"unexpected or repeated axiom report for {name}")
        axioms = {a.strip() for a in listing.split(",")} if listing else set()
        if extra := axioms - STANDARD:
            raise ValueError(f"{name}: unexpected kernel dependencies {sorted(extra)}")
        # Read the elaborated #check type immediately preceding this #print.
        signature = output[start:match.start()]
        start = match.end()
        head = re.search(rf"(?m)^@?{re.escape(name)}(?:\.\{{[^}}]*\}})?\s*:", signature)
        if not head or "⋯" in signature[head.end():]:
            raise ValueError(f"{name}: missing or truncated type")
        typ = signature[head.end():]
        given = tuple(label for label, pattern in INPUTS.items()
                      if re.search(rf"(?<![\w.])Elliptic\.{pattern}(?=\s*(?:→|\)))", typ))
        status = claims[name]["status"]
        if given != STATUSES[status]:
            raise ValueError(f"{name}: external inputs {given} disagree with {status}")
        results[name] = status, sorted(axioms)
    if results.keys() != claims.keys():
        raise ValueError(f"missing reports for {sorted(claims.keys() - results.keys())}")
    return results


def markdown(claims, results):
    lines = ["# Theorem dependencies", "",
             "The EFK input is `Elliptic.BNF.External` (also `Elliptic.EFK`). "
             "The invariant curve input from Legoll–Luskin–Moeckel is `Elliptic.Moser.External`. "
             "Each occurs as an explicit hypothesis in the indicated statements. "
             "The last column lists the kernel axioms reported by Lean.", "",
             "| Paper | Declaration | Status | Kernel axioms |", "| --- | --- | --- | --- |"]
    for name, row in claims.items():
        label = row["paper"].replace("|", r"\|")
        status, axioms = results[name]
        listed = ", ".join(f"`{a}`" for a in axioms) or "None"
        lines.append(f"| {label} | `{name}` | {status} | {listed} |")
    return "\n".join(lines) + "\n"


def run_probe(claims, *, public):
    cmd = ["lake", "env", "lean", str(PROBE) if public else "--stdin"]
    run = subprocess.run(cmd, input=None if public else probe(claims),
                         stdout=subprocess.PIPE, encoding="utf-8")
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    return run.stdout, parse_reports(run.stdout, claims)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--scan", action="store_true", help="check sources and map without running Lean")
    mode.add_argument("--print-axioms", action="store_true", help="print the public Lean probe")
    mode.add_argument("--markdown", action="store_true", help="write the verified table to stdout")
    args = parser.parse_args()
    os.chdir(ROOT)
    claims = read_claims()
    if args.print_axioms:
        sys.stdout.write(probe(claims))
        return
    public = scan_sources(claims)
    if args.scan:
        print(f"Source checks passed for {len(claims)} statements.")
        return

    targets = ["Elliptic"]
    if Path("RegistrySolution.lean").exists():
        targets.append("RegistrySolution")
    subprocess.run(["lake", "--no-cache", "build", *targets], stdout=sys.stderr, check=True)
    output, results = run_probe({name: claims[name] for name in public}, public=True)
    if len(public) != len(claims):
        output, full = run_probe(claims, public=False)
        if any(full[name] != results[name] for name in public):
            raise ValueError("public and complete theorem reports disagree")
        results = full
    table = markdown(claims, results)
    if args.markdown:
        sys.stdout.write(table)
    else:
        sys.stdout.write(output)
        if Path("AUDIT.md").exists() and Path("AUDIT.md").read_bytes() != table.encode():
            raise ValueError("AUDIT.md differs from python3 scripts/audit.py --markdown")
        print(f"Checked {len(claims)} theorem types and kernel axiom lists.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")
