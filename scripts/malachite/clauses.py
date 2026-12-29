#!/usr/bin/env python3
"""Which clause of a public function's contract could be dropped without contracts.rs noticing? Every clause that could must be in
UNDETECTED, with the reason.

usage: clauses.py [--jobs N] [--evidence FILE]

contracts.rs calls each public function (stated.py) and states what it got. Here each clause of each `ensures` becomes `true` in a copy
of the case, and only contracts.rs is verified: a function there that calls the changed one must fail. One run drops a clause of many
functions, but never of two that one function of contracts.rs calls, so a failure names its clause. Verus names the functions and the
calls. A compile error, a timeout, or a function that runs out of its budget without an error stops the script."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import queue
import re
import subprocess
import sys
import tempfile

import negative_controls as nc

PORT = "lib::ports::malachite::"
SAID = PORT + "contracts"
CASE_REL = nc.MOUNT + "/"

EMPTY = "nothing is in it, which contracts.rs says"
FRACTIONS = "a sound keeper and `standard` fix the four numbers of the thresholds, and contracts.rs asks for the same four"
CALLED = "`called`, the next clause, says it"
KEPT = "contracts.rs says that the log is the same, or what was added to it (`processed`)"
# (end of the function's path, start of the clause, why contracts.rs gets by without it)
UNDETECTED = [
    ("value_weights::impl&%0::new", "r.wf()", EMPTY),
    ("value_weights::impl&%0::new", "forall|v: V| #[trigger] r.wt(v) == 0", EMPTY),
    ("evidence::impl&%0::new", "r.wf()", EMPTY),
    ("evidence::impl&%0::new", "forall|a: Ctx::Address| #[trigger] r.pairs(a) ==", EMPTY),
    ("proposal_keeper::impl&%3::new", "r.wf()", EMPTY),
    ("proposal_keeper::impl&%3::new", "forall|a: Ctx::Address| #[trigger] r.pairs(a) ==", EMPTY),
    ("map::impl&%0::new", "r.wf()", EMPTY),
    ("map::impl&%0::new", "forall|k: K| (#[trigger] r.spec_get(k)) is None", EMPTY),
    ("map::impl&%1::new", "forall|k: K| !#[trigger] r.has(k)", EMPTY),
    ("keeper::impl&%4::new", "r.threshold_params == threshold_params", FRACTIONS),
    ("driver::driver::impl&%0::new", "r.threshold_params == threshold_params", FRACTIONS),
    ("driver::driver::impl&%0::move_to_height", "self.threshold_params == old(self).threshold_params", FRACTIONS),
    ("proposal_keeper::impl&%2::record_evidence", "forall|q: Round| #[trigger] self.props(q)", "the stored rounds are the same, which contracts.rs says"),
] + [(f"machine::impl&%2::{f}", c, why) for f in ("process", "detect_vote_equivocation", "record_proposal_evidence", "take_vote_evidence", "take_proposal_evidence")
     for c, why in (("self.ok()", CALLED), ("log_grows::<Ctx>(", KEPT))]


def flat(text):
    return re.sub(r"\s+", " ", text).strip()


def functions(scratch):
    """Verus' list of the functions (scripts/locality/parse_vir.py)."""
    log = Path(scratch) / "vir"
    r = subprocess.run([nc.VERUS, "--no-verify", "--cfg", "vstd_hash_wf", "--crate-name=lib", "--crate-type=lib", f"{nc.MOUNT}/src/malachite_harness.rs",
                        "--log", "vir", "--log", "vir-option=no_type", "--log-dir", str(log)], cwd=nc.REFLEX, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        raise SystemExit(r.stdout)
    subprocess.run([sys.executable, "scripts/locality/parse_vir.py", str(log / "crate.vir"), str(log / "funcs.json")], cwd=nc.REFLEX, check=True, stdout=subprocess.DEVNULL)
    return [f for f in json.loads((log / "funcs.json").read_text()) if (f["path"] or "").startswith(PORT) and f.get("file", "").startswith(CASE_REL)]


def split(text):
    """The spans of the clauses: the commas outside brackets and binders part them."""
    spans, depth, start, i, binder = [], 0, 0, 0, False
    while i < len(text):
        c = text[i]
        if text.startswith("//", i):
            i = text.index("\n", i)
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "|" and binder:
            binder = False
        elif c == "|" and re.search(r"(forall|exists|choose)\s*$", text[:i]):
            binder = True
        elif c == "," and depth == 0 and not binder:
            spans.append((start, i))
            start = i + 1
        i += 1
    spans.append((start, len(text)))
    return [(a, b) for a, b in spans if text[a:b].strip()]


def contract(src, line):
    """The span of what `ensures` says of the function whose head is the given line: up to the body's brace."""
    lines = src.split("\n")
    at = sum(len(l) + 1 for l in lines[:line])
    head = lines[line]
    if "ensures" in head and head.rstrip().endswith("}"):
        return at + head.index("ensures") + 7, at + head.rindex(" {", 0, head.rindex("}"))
    end = at + len(head) + 1
    for l in lines[line + 1:]:
        if l.strip() == "{" or l.strip().startswith("{ "):
            break
        end += len(l) + 1
    m = re.search(r"\bensures\b", src[at:end])
    return (at + m.end(), end) if m else None


def clauses(funcs):
    """(function, file, start, end, text) for each clause of each public function."""
    found = []
    for f in funcs:
        if f["path"].startswith((SAID, PORT + "published")) or "Exec" not in (f["mode"] or ""):
            continue
        file = f["file"].removeprefix(CASE_REL + "src/")
        src = (nc.CASE / "src" / file).read_text()
        lines, name = src.split("\n"), f["path"].split("::")[-1]
        head = next((i for i in range(f["line_lo"] - 1, f["line_hi"]) if re.match(rf"\s*pub (const )?fn {re.escape(name)}\b", lines[i])), None)
        if head is None:
            continue
        span = contract(src, head)
        if span is None:
            raise SystemExit(f"{f['path']}: a public function that ensures nothing")
        for a, b in split(src[slice(*span)]):
            found.append((f["path"], file, span[0] + a, span[0] + b, flat(src[span[0] + a:span[0] + b])))
    return found


def plan(items, users):
    """Runs: each takes at most one clause for every function of contracts.rs."""
    runs = []
    while items:
        busy, now, later = set(), [], []
        for it in items:
            if users[it[0]] & busy:
                later.append(it)
            else:
                busy |= users[it[0]]
                now.append(it)
        runs.append(now)
        items = later
    return runs


def drop(root, case, run, said):
    """The functions of contracts.rs that fail without the clauses of this run."""
    old = {file: (case / file).read_text() for file in {it[1] for it in run}}
    for file, text in old.items():
        for _, _, a, b, _ in sorted((it for it in run if it[1] == file), key=lambda it: -it[2]):
            part = text[a:b]
            text = text[:a] + part[:len(part) - len(part.lstrip())] + "true" + part[len(part.rstrip()):] + text[b:]
        (case / file).write_text(text)
    out = subprocess.run([nc.VERUS, "--cfg", "vstd_hash_wf", "--crate-type=lib", f"{nc.MOUNT}/src/malachite_harness.rs", "--verify-only-module", "ports::malachite::contracts"],
                         cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env={**os.environ, "VTIMEOUT": "1800"}).stdout
    for file, text in old.items():
        (case / file).write_text(text)
    if "timed out" in out or "error[" in out or not re.search(r"verification results:: \d+ verified, \d+ errors?", out):
        raise SystemExit("not a proof outcome\n" + out)
    failed, spent = set(), set()
    for error in re.split(r"^(?=error|warning|note)", out, flags=re.M):
        if error.startswith("error"):
            here = {f["path"] for f in said for l in re.findall(r"contracts\.rs:(\d+):\d+", error) if f["line_lo"] <= int(l) <= f["line_hi"]}
            if "resource limit" in error.split("\n")[0]:
                spent |= here
            else:
                failed |= here
    # a function that found an error and then ran out while it looked for more has failed; one that only ran out has not
    if spent - failed:
        raise SystemExit("not a proof outcome: " + ", ".join(sorted(spent - failed)) + "\n" + out)
    return failed


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--evidence")
    args.add_argument("--jobs", type=int, default=1)
    args = args.parse_args()
    lines = [subprocess.run([nc.VERUS, "--version"], text=True, stdout=subprocess.PIPE).stdout.strip(), f"reflex {nc.state(nc.REFLEX)}", f"case {nc.state(nc.CASE)}"]
    with tempfile.TemporaryDirectory(prefix="malachite-clauses-") as scratch:
        funcs = functions(scratch)
        said = [f for f in funcs if f["path"].startswith(SAID) and "Exec" in (f["mode"] or "")]
        items = clauses(funcs)
        users = {p: {f["path"] for f in said if p in f["sections"].get("body", [])} for p in {it[0] for it in items}}
        runs = plan(items, users)
        copies = queue.SimpleQueue()
        for i in range(max(1, args.jobs)):
            root = Path(scratch) / str(i)
            root.mkdir()
            copies.put((root, nc.copy_case(root)))

        def go(run):
            root, case = copies.get()
            try:
                return drop(root, case, run, said)
            finally:
                copies.put((root, case))

        with ThreadPoolExecutor(max(1, args.jobs)) as pool:
            failed = list(pool.map(go, runs))
    bad, used, open_ = [], set(), 0
    for run, broken in zip(runs, failed):
        for path, _, _, _, text in run:
            name = path.removeprefix(PORT)
            if users[path] & broken:
                lines.append(f"noticed: {name}: {text}")
                continue
            why = [i for i, (p, c, _) in enumerate(UNDETECTED) if name.endswith(p) and text.startswith(c)]
            open_ += 1
            used |= set(why)
            lines.append(f"not noticed, {UNDETECTED[why[0]][2]}: {name}: {text}" if why else f"NOT NOTICED: {name}: {text}")
            if not why:
                bad.append(lines[-1])
    bad += [f"noticed after all: {UNDETECTED[i][:2]}" for i in range(len(UNDETECTED)) if i not in used]
    lines.append(f"{len(users)} public functions, {len(items)} clauses: contracts.rs fails without {len(items) - open_} of them, and {open_ - sum('NOT NOTICED' in b for b in bad)} are listed undetected deletions (no implication proof)")
    if args.evidence:
        Path(args.evidence).write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:3] + lines[-1:]))
    if bad:
        raise SystemExit("\n".join(bad))


if __name__ == "__main__":
    main()
