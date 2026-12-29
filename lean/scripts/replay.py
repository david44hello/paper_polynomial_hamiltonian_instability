#!/usr/bin/env python3
"""Check the safe declarations in the library and solution on one shared export."""
# Copyright (C) Dave Goel 2026--now. See LICENSE.
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from audit import STANDARD, read_claims

NATIVE = ("leanchecker", "leanchecker-paranoid")
DECL = tuple(('{"' + key + '":').encode() for key in
             ("axiom", "def", "thm", "opaque", "quot", "inductive"))


def name_parts(literal):
    # A quoted dot belongs to its component. Unquoted digits give numeric components.
    parts = []
    pos = 0
    while pos < len(literal):
        if literal[pos] == "«":
            end = literal.index("»", pos + 1) + 1
            parts.append(literal[pos + 1:end - 1])
        else:
            end = literal.find(".", pos)
            if end == -1:
                end = len(literal)
            part = literal[pos:end]
            parts.append(int(part) if re.fullmatch("[0-9]+", part) else part)
        if end < len(literal) and literal[end] != ".":
            raise ValueError(f"invalid name {literal}")
        pos = end + 1
    return tuple(parts)


def inventory(export, requested):
    names = {0: ()}
    found, axioms = set(), set()
    records = quotients = extra_members = 0
    digest = hashlib.sha256()
    with export.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                record = json.loads(line)
                node = record.get("str") or record["num"]
                component = node["str"] if "str" in node else int(node["i"])
                names[record["in"]] = names[node["pre"]] + (component,)
            elif line.startswith(DECL):
                (kind, body), = json.loads(line).items()
                records += 1
                if kind == "inductive":
                    members = body["types"] + body["ctors"] + body["recs"]
                    extra_members += len(members) - 1
                    found.update(names[entry["name"]] for entry in members)
                else:
                    found.add(names[body["name"]])
                    quotients += kind == "quot"
                    if kind == "axiom":
                        axioms.add(".".join(map(str, names[body["name"]])))
    missing = [name for name in requested if name_parts(name) not in found]
    if not requested or not records or missing or axioms - STANDARD:
        raise SystemExit(f"incomplete export or unexpected axioms: {missing[:5]}, {sorted(axioms)}")
    print(f"{len(requested)} names checked, {records} records, axioms {sorted(axioms)}")
    print(f"{digest.hexdigest()}  {export}")
    return records, records - max(0, quotients - 1), records + extra_members, digest.hexdigest()


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def snapshot(bin_dir, extra):
    sources = [Path("Elliptic.lean"), *sorted(Path("Elliptic").rglob("*.lean"))]
    if Path("RegistrySolution.lean").exists():
        sources.append(Path("RegistrySolution.lean"))
    files = [*sources, Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json"),
             Path("CLAIM_MAP.tsv"), *sorted(Path("scripts").glob("*.*"))]
    files.extend(p for p in (Path("PrintAxioms.lean"), Path("comparator.json"),
                             Path("RegistryChallenge.lean"), Path("FROZEN_STATEMENTS_SHA256SUMS"))
                 if p.is_file())
    for source in sources:
        base = Path(".lake/build/lib/lean") / source
        files.extend(base.with_suffix(s) for s in (".olean", ".olean.server", ".olean.private"))
    tools = (*NATIVE, "lean", "lake", "leanexport", "lean4lean", "nanoda_bin", "con-leche", "con-ron")
    files.extend(bin_dir / tool for tool in tools)
    if extra:
        files.append(extra)
    return sources, "".join(f"{sha256(path)}  {path}\n" for path in files)


def native_replay(bin_dir, work, modules):
    # Both native tools expand a prefix to include its descendants.
    roots = sorted({name.split(".")[0] for name in modules})
    for checker in NATIVE:
        print(f"{checker} on {len(modules)} modules", flush=True)
        path = work / f"native-{checker}.log"
        with path.open("wb") as log:
            subprocess.run(["lake", "env", bin_dir / checker, "--verbose", *roots],
                           stdout=log, stderr=subprocess.STDOUT, check=True)
        seen = re.findall(r"^replaying (\S+)$", path.read_text(encoding="utf-8"), re.M)
        if sorted(seen) != sorted(modules):
            raise SystemExit(f"missing, extra or repeated native module in {path}")


def export_library(bin_dir, work, sources, modules):
    oleans = [Path(".lake/build/lib/lean") / path.with_suffix(".olean") for path in sources]
    with (work / "excluded.log").open("wb") as log:
        names = subprocess.check_output([bin_dir / "lean", "--run", "scripts/ListConstants.lean",
                                         *oleans], stderr=log, encoding="utf-8").splitlines()
    if not names or not all(names):
        raise SystemExit("empty declaration inventory or name")
    # Generated equation theorems can occur in more than one module.
    (work / "occurrences.txt").write_text("\n".join(names) + "\n", encoding="utf-8")
    total = len(names)
    names = list(dict.fromkeys(names))
    if missing := read_claims().keys() - set(names):
        raise SystemExit(f"missing from the safe declaration inventory: {sorted(missing)}")
    print(f"{total} safe module entries, {len(names)} distinct names", flush=True)
    print("Unsafe and partial compiler declarations are excluded. See excluded.log.")
    (work / "names.txt").write_text("\n".join(names) + "\n", encoding="utf-8")
    export = work / "library.ndjson"
    with export.open("wb") as stream:
        subprocess.run(["lake", "env", bin_dir / "leanexport", *modules, "--", *names],
                       stdout=stream, check=True)
    return export, inventory(export, names)


def run_checked(work, label, command, pattern):
    path = work / (label + ".log")
    print(f"Checking export with {label}", flush=True)
    with path.open("wb") as log:
        subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True)
    if not re.search(pattern, path.read_text(encoding="utf-8"), re.M):
        raise SystemExit(f"missing acceptance or wrong declaration count in {path}")


def check_export(bin_dir, work, export, counts, extra, jobs):
    # lean4lean combines the quotient records. NanoDa counts each member
    # of an inductive block. The other counting checkers count records.
    records, l4l, nano, digest = counts
    (work / "export.sha256").write_text(f"{digest}  {export.name}\n", encoding="utf-8")
    config = work / "nanoda.json"
    config.write_text(json.dumps(dict(export_file_path=str(export), use_stdin=False,
        permitted_axioms=sorted(STANDARD), unpermitted_axiom_hard_error=True, num_threads=1,
        nat_extension=True, string_extension=True, print_success_message=True,
        pp_to_stdout=True)), encoding="utf-8")
    commands = []
    checkers = {"bundled": bin_dir / "nanoda_bin"}
    if extra:
        checkers["standalone"] = extra
    for label, binary in checkers.items():
        help_text = subprocess.check_output([binary, "--help"], stderr=subprocess.STDOUT, text=True)
        version = f"{binary} {help_text.splitlines()[0]}"
        print(version)
        (work / f"nanoda-{label}.version").write_text(version + "\n", encoding="utf-8")
        commands.append(("nanoda-" + label, [binary, config],
                         f"^Checked {nano} declarations with no errors$"))
    commands.append(("lean4lean", [bin_dir / "lean4lean", "--import", export],
                     rf"^checked {l4l} declarations\b"))
    for name in ("con-leche", "con-ron"):
        commands.append((name, [bin_dir / name, "--jobs=1", export],
                         rf"^{name}: accepted {records} declarations\b"))
    for name in NATIVE:
        commands.append((name, [bin_dir / name, "--from-export", export],
                         r"^Lean default kernel accepts the solution$"))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(run_checked, work, *command) for command in commands]
        for task in tasks:
            task.result()
    if sha256(export) != digest:
        raise SystemExit("export changed during verification")


def main(bin_dir, work):
    jobs = int(os.environ.get("REPLAY_JOBS", "1"))
    if not 1 <= jobs <= 4:
        raise SystemExit("REPLAY_JOBS must be between 1 and 4")
    extra = os.environ.get("NANODA_BIN")
    if extra:
        extra = Path(extra).resolve(strict=True)
        if extra.samefile(bin_dir / "nanoda_bin"):
            raise SystemExit("NANODA_BIN must identify a separate executable")
    sources, before = snapshot(bin_dir, extra)
    (work / "inputs.sha256").write_text(before, encoding="utf-8")
    modules = [".".join(path.with_suffix("").parts) for path in sources]
    (work / "modules.txt").write_text("\n".join(modules) + "\n", encoding="utf-8")
    native_replay(bin_dir, work, modules)
    export, counts = export_library(bin_dir, work, sources, modules)
    check_export(bin_dir, work, export, counts, extra, jobs)
    if snapshot(bin_dir, extra)[1] != before:
        raise SystemExit("inputs changed during replay")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("Run scripts/kernel_replay.sh")
    try:
        main(Path(sys.argv[1]), Path(sys.argv[2]).resolve())
    except subprocess.CalledProcessError as error:
        sys.exit(f"{error.cmd[0]} failed with exit code {error.returncode}. See {sys.argv[2]}")
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"Replay failed: {error}")
