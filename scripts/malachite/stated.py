#!/usr/bin/env python3
"""What Verus cannot tell of the port by itself: it knows no function that a statement does not name, no memory, no code outside `verus!`,
and no build but the one it reads.

usage: stated.py <funcs.json of scripts/locality/parse_vir.py>

1. Every public function is called in contracts.rs. Verus resolves the calls, including overloaded names.
   This is a coverage check. clauses.py measures sensitivity to individual postcondition deletions.
2. Verus has read every function of contracts.rs and published.rs.
3. The port implements no trait but `Leaf`, whose contract contracts.rs states (`As`, `Is`), and the model's `Dom`, which has no code.
   Any other would be a way to call the port that 1 does not see. The derived ones are `Copy`, `Clone` and equality.
4. Room is asked for in one place, the function whose precondition `round_room` in contracts.rs states.
5. Outside `verus!` there are only `use` and `mod`. No code depends on the build (`cfg`), and no other attribute is there than those listed.
6. The host trust boundary has the reviewed methods and modes, with counterparts in contracts.rs.
negative_controls.py has a wrong port for each of 1, 3, 4 and 5."""
import json
import re
import sys
from pathlib import Path

PORT = "lib::ports::malachite::"
SAID = PORT + "contracts"
CASE = Path(__file__).resolve().parents[2]
CASE_REL = "cases/malachite-ported/"
DIR = CASE / "src/ports/malachite"
CLAIM = ("contracts.rs", "published.rs")
TRAITS = {"Leaf", "t::Dom"}
ROOM = re.compile(r"\b\w*(?:capacity|reserve|resize|repeat|from_elem)\w*\((?:[^()]|\([^()]*\))*\)|\bvec!\s*[\[(][^;\])]*;")
ROOMS = ["votekeeper/keeper.rs: with_capacity(num_votes)"]
ATTRIBUTES = re.compile(r"trigger(?: .*)?|verifier::opaque|verifier::reject_recursive_types\(Ctx\)|derive\((?:(?:Copy|Clone|PartialEq|Eq|Structural)(?:, )?)+\)")
WORDS = re.compile(r"\b(?:cfg|cfg_attr|debug_assertions|unsafe|static|extern|macro_rules|include|include_str|dyn)\b")


def source(p):
    """A file without its comments."""
    return re.sub(r"//.*", "", p.read_text())


def traits(text):
    """The trait of each `impl .. for ..`: the generic parameters are read over."""
    for head in re.findall(r"^\s*(?:unsafe\s+)?impl\b([^{;]*)\{", text, re.M):
        head = head.replace("->", "")
        while re.search(r"<[^<>]*>", head):
            head = re.sub(r"<[^<>]*>", "", head)
        if " for " in head:
            yield head.split(" for ")[0].strip()


def outside(text):
    """What stands outside `verus! { .. }`, without `use` and `mod`."""
    text = re.sub(r'"(?:[^"\\]|\\.)*"', '""', text)
    while m := re.search(r"^verus! \{", text, re.M):
        depth, i = 1, m.end()
        while depth and i < len(text):
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
        text = text[:m.start()] + text[i:]
    return [x.strip() for x in re.sub(r"\b(?:pub )?use [^;]*;|\bpub mod \w+;", "", text).split("\n") if x.strip()]


def fail(what, lines):
    if lines:
        sys.exit(what + ":\n" + "\n".join(lines))


def host_methods(funcs):
    """Count the actual application obligations separately from trusted proof exceptions."""
    expected = set()
    for trait, mirror, names in [
        ("Leaf", "HostLeaf", "clone eq"),
        ("Height", "HostHeight", "below zero lt"),
        ("Value", "HostValue", "spec_id id"),
        ("ValidatorSet", "HostSet", "vals law count total_voting_power get_by_address"),
    ]:
        for name in names.split():
            mode = {"below": "Spec", "spec_id": "Spec", "vals": "Spec", "law": "Proof"}.get(name, "Exec")
            expected.add((f"types::{trait}::{name}", mode))
            expected.add((f"contracts::{mirror}::{name}", mode))
    found = {(f["path"].removeprefix(PORT), f["mode"]) for f in funcs
             if "TraitMethodDecl" in f["kind"] and not f["has_body"]}
    fail("missing host declaration", sorted(f"{mode} {p}" for p, mode in expected - found))
    fail("unreviewed host declaration", sorted(f"{mode} {p}" for p, mode in found - expected))
    count = sum(p.startswith("types::") for p, _ in found)
    print(f"Port trust review covered {count} host methods and their independent declarations in contracts.rs")


def main():
    funcs = [f for f in json.load(open(sys.argv[1])) if (f["path"] or "").startswith(PORT) and f.get("file", "").startswith(CASE_REL)]
    calls = {f["path"]: set(f["sections"].get("body", [])) for f in funcs if f["path"].startswith(SAID)}
    files = {str(p.relative_to(DIR)): source(p) for p in sorted(DIR.rglob("*.rs"))}
    port = {f: text for f, text in files.items() if f not in CLAIM}
    # 1
    text, public = {}, {}
    for f in funcs:
        if f["path"].startswith(SAID) or f["path"].startswith(PORT + "published") or "Exec" not in (f["mode"] or ""):
            continue
        lines = text.setdefault(f["file"], (CASE / f["file"].removeprefix(CASE_REL)).read_text().split("\n"))
        name = f["path"].split("::")[-1]
        head = next((l for l in lines[f["line_lo"] - 1:f["line_hi"]] if re.search(rf"\bfn {re.escape(name)}\b", l)), "")
        if re.match(r"\s*pub (const )?fn ", head):
            public[f["path"]] = f"{f['file']}:{f['line_lo']}: {f['path'].removeprefix(PORT)}"
    missing = [p for p in public if not any(p in c for c in calls.values())]
    print(f"{len(public)} public functions, {len(public) - len(missing)} called in contracts.rs")
    fail("not said again", [public[p] for p in missing])
    # 5
    fail("outside verus!", [f"{f}: {x}" for f, t in files.items() for x in outside(t)][:20])
    fail("not every build is this one", [f"{f}: {x}" for f, t in files.items() for x in WORDS.findall(t)])
    fail("another attribute", [f"{f}: {x}" for f, t in port.items() for x in re.findall(r"#!?\[((?:[^\[\]]|\[[^\]]*\])*)\]", t) if not ATTRIBUTES.fullmatch(x)])
    # what the text has must be what Verus saw
    written = sum(len(re.findall(r"^\s*pub (?:const |async )*fn ", t, re.M)) for t in port.values())
    if written != len(public):
        sys.exit(f"the source has {written} public functions, Verus {len(public)}")
    # 2
    for f in CLAIM:
        seen = {x["path"].split("::")[-1] for x in funcs if x["path"].startswith(PORT + f.removesuffix(".rs"))}
        fail("Verus has not read", [f"{f}: {n}" for n in re.findall(r"^(?:pub )?(?:open spec |spec |proof )?fn (\w+)", files[f], re.M) if n not in seen])
    # 3 and 4
    fail("another trait", [f"{f}: {t}" for f, x in port.items() for t in traits(x) if t not in TRAITS])
    rooms = [f"{f}: {x}" for f, t in port.items() for x in ROOM.findall(t)]
    fail("room asked for elsewhere", [x for x in rooms if x not in ROOMS or rooms.count(x) > 1])
    if rooms != ROOMS:
        sys.exit("room is not asked for where round_room says")
    print(f"{sum(1 for t in port.values() for _ in traits(t))} trait implementations, of {' and '.join(sorted(TRAITS))}; room asked for in {len(rooms)} place; one build, all of it in verus!")
    host_methods(funcs)


main()
