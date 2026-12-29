#!/usr/bin/env python3
"""Compare the port with the pinned upstream, function by function, and check that every difference is accounted for.

  scripts/malachite/port_diff.py <upstream src> [--show [name] | --lines [file]]

The pinned file inventory is closed on both sides. A second ledger checks every normalized
edit and every changed raw source range, including additions outside the declaration reader.
The comparison assumes the layout of these sources. It is not a general Rust parser.

Both sides are read as tokens, without comments, attributes and tests. On the port's side what Verus erases is
removed first: contracts, proofs, ghost lets, arguments and fields, and specification functions. What is left must be upstream's function token for token. If it is not:

- the port's function carries a `[port, T<n>, ..]` tag for each kind of change, or `[fix F<n>]` for a fix, and
- docs/ghost-log/malachite/port-audit.md has a row for the function that names the same tags.

An upstream function with no counterpart needs a `not ported` row, and a port function with no counterpart a row with
its tags. A row for a function that does not differ is an error too.

The types and constants of the files are compared in the same way: each struct, enum, constant and type alias, by its fields, variants or value.
"""
import difflib
import hashlib
from pathlib import Path
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASE = os.path.join(HERE, "..", "..")
PORT = os.path.join(CASE, "src/ports/malachite")
AUDIT = os.path.join(CASE, "docs/ghost-log/malachite/port-audit.md")
# Upstream's files and the port's, by the name the rows use.
FILES = {
    "driver.rs": (["core-driver/src/driver.rs"], ["driver/driver.rs"]),
    "error.rs": (["core-driver/src/error.rs"], ["driver/error.rs"]),
    "input.rs": (["core-driver/src/input.rs"], ["driver/input.rs"]),
    "mux.rs": (["core-driver/src/mux.rs"], ["driver/mux.rs"]),
    "output.rs": (["core-driver/src/output.rs"], ["driver/output.rs"]),
    "proposal_keeper.rs": (["core-driver/src/proposal_keeper.rs"], ["driver/proposal_keeper.rs"]),
    "count.rs": (["core-votekeeper/src/count.rs"], ["votekeeper/count.rs"]),
    "evidence.rs": (["core-votekeeper/src/evidence.rs"], ["votekeeper/evidence.rs"]),
    "keeper.rs": (["core-votekeeper/src/keeper.rs"], ["votekeeper/keeper.rs"]),
    "round_votes.rs": (["core-votekeeper/src/round_votes.rs"], ["votekeeper/round_votes.rs"]),
    "round_weights.rs": (["core-votekeeper/src/round_weights.rs"], ["votekeeper/round_weights.rs"]),
    "value_weights.rs": (["core-votekeeper/src/value_weights.rs"], ["votekeeper/value_weights.rs"]),
    "state.rs": (["core-state-machine/src/state.rs"], ["state_machine/state.rs"]),
    "state_machine.rs": (["core-state-machine/src/state_machine.rs"], ["state_machine/state_machine.rs"]),
    "sm/input.rs": (["core-state-machine/src/input.rs"], ["state_machine/input.rs"]),
    "sm/output.rs": (["core-state-machine/src/output.rs"], ["state_machine/output.rs"]),
    "transition.rs": (["core-state-machine/src/transition.rs"], ["state_machine/transition.rs"]),
    "types.rs": ([f"core-types/src/{x}.rs" for x in "certificate context lib proposal round signed_message threshold timeout validator_set value vote".split()], ["types.rs"]),
    # a stand-in for a library: every function is the port's own
    "map.rs": ([], ["map.rs"]),
}
# not port code: proofs, the call boundary with its journal, and the second statement of the contracts
DRIVERS = ["view.rs", "machine.rs", "exec_bridge.rs", "published.rs", "contracts.rs", "votekeeper/tally.rs"] + [f"driver/{x}.rs" for x in "arrivals claims coupling feed glue model settled takes".split()]
# All release-independent exclusions are named, including non-standard test filenames.
EXCLUDED = {
    "core-driver": "lib driver_tests proposal_keeper_tests",
    "core-state-machine": "lib traces/line traces/mod traces/trace",
    "core-votekeeper": "lib count_tests evidence_tests round_votes_tests",
    "core-types": "certificate_tests error height height_params proposal_part ser ser/borsh signing timeouts utils/height utils/mod validator_proof vote_extension",
}
DRIVERS += ["reference.rs", "memory.rs", "shown.rs", "driver/prompt.rs", "mod.rs", "state_machine/mod.rs", "driver/mod.rs", "votekeeper/mod.rs"]


TOKEN = re.compile(r"""b?"(?:\\.|[^"\\])*"|b?'(?:\\.[^']*|[^'\\])'|'\w+|\d[\w.]*(?<!\.)|\w+|=>|->|::|==|!=|<=|>=|&&|\|\||\.\.=?|[-+*/%]=|\S""", re.S)
TAG = re.compile(r"\[port, (T\d+(?:, T\d+)*)\]|\[fix (F\d+)\]")
GHOST_FIELDS = ["log", "orderly"]
# Names the port gives a result so that a proof can stand between it and its use: read as the result itself.
NAMED = "r picked fed_output kept_output".split()


# Both sides are read with these applied (port-audit.md, "Read as the same").
READINGS = [
    (r"\b(?:trace|debug|info|warn|error)!\((?:[^()\"]|\"[^\"]*\"|\([^()]*\))*\);", ""),  # log lines
    (r"\bCtx::(Proposal|Vote)\b", r"\1<Ctx>"),  # T2: the traits as structs
    (r"\bCtx::Validator\b", "Validator<Ctx::Address>"),
    (r"\.message\.(?=\w+\()", "."),  # `Deref` of a signed message
    (r"\bcrate::state_machine::", "super::state_machine::"),
    (r"\bmalachitebft_core_votekeeper::EvidenceMap\b", "VoteEvidenceMap"),
    (r"\bWeight\b", "VotingPower"),  # upstream's own alias
    (r"\bwhere\s+Ctx: Context,?|(?<=<Ctx): Context(?=>)", ""),
    (r"(?<=&)'a |<'a>", ""),
]

# Types and constants are read with these too.
TYPE_READINGS = [
    (r"\bBTree(Map|Set)\b", r"Vec\1"),  # T5
    (r"<Ctx::Value as Value>::Id\b", "ValueId<Ctx>"),  # the two aliases as what they stand for
    (r"(?<!type )\bSignature<Ctx>", "Ctx::Signature"),
    (r"<Ctx as Context>::(Proposal|Vote)\b", r"\1<Ctx>"),  # T2
    (r"\bDuration\b", "u128"),  # T3
    (r"= 1 << (\d)", lambda m: f"= {1 << int(m[1])}"),
]


def tags_in(text):
    return {t for x in TAG.findall(text) for t in (x[0] or x[1]).split(", ")}


def strip_comments(text):
    out = []
    for line in text.split("\n"):
        quoted = False
        for i, c in enumerate(line):
            if c == '"' and line[i - 1:i] != "\\" and line[i - 1:i + 2] != "'\"'":
                quoted = not quoted
            if not quoted and line.startswith("//", i):
                line = line[:i]
                break
        out.append(line)
    return "\n".join(out)


def close(tokens, i):
    """The index after the bracket that closes the one at i."""
    depth = 0
    while True:
        depth += (tokens[i] in "([{") - (tokens[i] in ")]}")
        i += 1
        if depth == 0:
            return i


def erase_contracts(text):
    """Drop requires / ensures / invariant / decreases up to the line that opens the body (it starts with `{`, by the
    port's layout, and is indented like the line that began the function, loop or closure)."""
    text = re.sub(r"(?m)( fn .*?) (?:requires|ensures) .*? (\{ .* \})$", r"\1 \2", text)  # all on one line
    out, skipping = [], None
    for line in text.split("\n"):
        m = re.match(r"(\s*)(requires|ensures|invariant|invariant_except_break|decreases)\b", line)
        if m and skipping is None:
            skipping = len(m[1])
        if skipping is not None and re.match(r"\s*\{", line) and len(line) - len(line.lstrip()) < skipping:
            skipping = None
        if skipping is None:
            out.append(line)
    return "\n".join(out)


def erase_proofs(text):
    while m := re.search(r"\bproof \{|\bassert(?: forall\b|\s*\()", text):
        i, depth = m.end(), 0 if m[0].endswith("forall") else 1
        proof = m[0].startswith("proof")
        while depth or not (proof or text[i] == ";" or text[i - 1] == "}"):
            depth += (text[i] in "([{") - (text[i] in ")]}")
            i += 1
        if not proof and text[i] == ";":
            i += 1
        text = text[:m.start()] + text[i:]
    return text


def erase_ghost(t):
    out, i = [], 0
    while i < len(t):
        if t[i] == "let" and t[i + 1] in ("ghost", "tracked"):
            while t[i] != ";":
                i = close(t, i) if t[i] in "([{" else i + 1
            i += 1
        elif t[i] == "Ghost" and t[i + 1] == "(":
            i = close(t, i + 1)
            if i < len(t) and t[i] == ":":  # a parameter: its type goes too
                depth = 0
                while not (depth == 0 and t[i] in ",)"):
                    depth += (t[i] in "<(") - (t[i] in ">)")
                    i += 1
            if out[-1] == ",":
                out.pop()
        elif t[i:i + 2] == ["self", "."] and t[i + 2] in GHOST_FIELDS and t[i + 3] == "=":
            while t[i] != ";":
                i = close(t, i) if t[i] in "([{" else i + 1
            i += 1
        elif t[i] in GHOST_FIELDS and t[i + 1] == ":" and t[i - 1] in (",", "{"):  # in a struct literal
            i += 2
            while t[i] not in (",", "}"):
                i = close(t, i) if t[i] in "([{" else i + 1
            i += t[i] == ","
        elif t[i] == "->" and t[i + 1] == "(" and t[i + 3] == ":":
            end = close(t, i + 1)
            out += ["->"] + t[i + 4:end - 1]
            i = end
        else:
            out.append(t[i])
            i += 1
    return out


def named(t):
    """`let N = E; .. N` as `E` where N is in NAMED and used once."""
    i = 0
    while i < len(t):
        if t[i] == "let" and t[i + 1] in NAMED and t[i + 2] == "=":
            n, j = t[i + 1], i + 3
            while t[j] != ";":
                j = close(t, j) if t[j] in "([{" else j + 1
            value, rest = t[i + 3:j], t[j + 1:]
            if n in rest:
                k = rest.index(n)
                t = t[:i] + rest[:k] + value + rest[k + 1:]
                continue
        i += 1
    return t


def normal(t):
    """Layout only: trailing commas, type arguments the port must write, and an arm or statement with or without its own braces."""
    out, i = [], 0
    while i < len(t):
        if t[i:i + 5] == ["::", "<", "Ctx", ">", "("]:
            i += 4
            continue
        if t[i] == "," and i + 1 < len(t) and t[i + 1] in ")]}":
            i += 1
            continue
        if t[i] == "=>" and t[i + 1] == "{":
            end = close(t, i + 1)
            body, depth = t[i + 2:end - 1], 0
            for x in body[:-1]:
                depth += (x in "([{") - (x in ")]}")
                if depth == 0 and x == ";" or x == "let":
                    break
            else:
                if body and body[-1] == ";":
                    body.pop()
                t = t[:i + 1] + body + ([] if t[end] in (",", "}") else [","]) + t[end:]
        out.append(t[i])
        i += 1
    return [x for i, x in enumerate(out) if not (x == "," and i + 1 < len(out) and out[i + 1] in ")]}")]


def functions(root, path, port):
    """{(impl type, name): (tokens, tags)} of a file."""
    text = open(os.path.join(root, path)).read()
    if not port:
        text = re.split(r"\n#\[cfg\(test\)\]\nmod \w+ \{", text)[0]
    lines, found = text.split("\n"), {}
    owner, depth_of_owner = "", 0
    i = 0
    while i < len(lines):
        line = lines[i]
        if port and re.match(r"pub trait \w+.*\{$", line):
            # a contract with the host: declarations only
            while lines[i] != "}":
                if re.match(r"    \{", lines[i]):
                    sys.exit(f"{path}: a method of a host trait has a body")
                i += 1
            continue
        m = re.match(r"(\s*)(?:unsafe )?(?:impl|trait|pub trait|pub\(crate\) trait)(?:<[^{]*?>)?\s+(.*?)\s*(?:where.*)?\{?\s*$", line)
        if m and re.match(r"\s*(impl|trait|pub)", line) and " fn " not in line:
            owner = re.sub(r"^.* for ", "", m[2])
            owner = re.sub(r"&?'\w+ ?|<.*>|:.*", "", owner).strip()
            # Keep trait specializations with otherwise identical method names distinct.
            if "IntoIterator for " in line:
                owner += " (borrowed)" if "for &" in line else " (owned)"
            if m[2].startswith("From<"):
                owner += " " + m[2].split(" for ")[0]
        if re.match(r"\}", line):
            owner = ""
        m = re.match(r"(\s*)(?:pub(?:\(\w+\))? )?((?:open |closed |uninterp |broadcast )*(?:spec|proof) )?(?:const )?fn (\w+)", line)
        if m:
            # up to the `}` at the function's own indentation, or a one-line body
            j = i
            while not (re.match(re.escape(m[1]) + r"(\}|\{.*\}$)", lines[j]) or (j == i and re.search(r"[;}]\s*$", line)) or re.match(re.escape(m[1]) + r"(\) .*|.*);\s*$", lines[j]) and "{" not in "".join(lines[i:j + 1])):
                j += 1
            head = i
            while head > 0 and re.match(r"\s*(//|#\[)", lines[head - 1]):
                head -= 1
            body = "\n".join(lines[i:j + 1])
            if not m[2]:
                tags = tags_in("\n".join(lines[head:j + 1]))
                code = strip_comments(body)
                if port:
                    code = re.sub(r"\bhide\(\w+\);", "", erase_contracts(erase_proofs(code)))
                for a, b in READINGS:
                    code = re.sub(a, b, code, flags=re.S)
                name = f"{path}: {m[3]}"
                tokens = TOKEN.findall(re.sub(r"#\[[^\n]*\]", "", code))
                if port:
                    try:
                        tokens = named(erase_ghost(tokens))
                    except IndexError:
                        sys.exit(f"{name}: unbalanced\n{code}")
                if tokens[0] == "pub":
                    tokens = tokens[close(tokens, 1) if tokens[1] == "(" else 1:]
                key = (owner, m[3])
                if port and key == ("PerRound", "proposal_place"):
                    key = (owner, "proposal_validity_mut")
                insert(found, key, (normal(tokens), tags), path)
            i = j
        i += 1
    return found


def types(root, path, port):
    """{(kind, name): (tokens, tags)} of a file's types and constants."""
    text = open(os.path.join(root, path)).read()
    if not port:
        text = re.split(r"\n#\[cfg\(test\)\]\nmod \w+ \{", text)[0]
    found = {}
    for m in re.finditer(r"(?m)^[ ]*(?:pub(?:\(\w+\))? )?(struct|enum|const|type) (?!fn\b)(\w+)", text):
        code = re.sub(r"#\[(?:[^\[\]]|\[[^\]]*\])*\]", "", strip_comments(text[m.start():]))
        for a, b in READINGS + TYPE_READINGS:
            code = re.sub(a, b, code, flags=re.S)
        t, i = TOKEN.findall(code), 0
        while t[i] not in (";", "{", "("):
            i += 1
        if m[1] in ("struct", "enum") and t[i] != ";":
            t = t[:close(t, i)]
        else:
            while t[i] != ";":
                i = close(t, i) if t[i] in "([{" else i + 1
            t = t[:i]
        # who may see it, and the ghost fields
        out, i = [], 0
        while i < len(t):
            if t[i] == "pub":
                i = close(t, i + 1) if t[i + 1] == "(" else i + 1
            elif port and t[i] in GHOST_FIELDS and t[i + 1] == ":":
                while t[i] != "," and t[i] != "}":
                    i += 1
                i += t[i] == ","
            else:
                out.append(t[i])
                i += 1
        # the type's own parameters by their place
        if m[1] in ("struct", "enum") and out[2] == "<":
            head = out[3:out.index("{") if "{" in out else len(out)]
            for n, x in enumerate(x for x in head if re.fullmatch(r"[A-Z]\w*", x) and x not in ("Ctx", "Context", "Msg")):
                out = [f"_{n}" if y == x else y for y in out]
            out = [y for i, y in enumerate(out) if not (y == "Context" and out[i - 1] == ":" or y == ":" and out[i + 1:i + 2] == ["Context"])]
        if port and {"Seq", "ISet"} & set(out):  # ghost
            continue
        above = re.search(r"((?:[ ]*(?://|#\[)[^\n]*\n)*)$", text[:m.start()])[1]
        name = m[2]
        if name in ("Item", "IntoIter"):
            impl = text[:m.start()].rsplit("\nimpl", 1)[1].splitlines()[0]
            name += " (borrowed)" if "for &" in impl else " (owned)"
        insert(found, (m[1], name), (normal(out), tags_in(above)), path)
    return found


def insert(dest, key, value, where):
    if key in dest:
        sys.exit(f"{where}: duplicate key {key}, qualify the implementation")
    dest[key] = value


def declarations(root, paths, port):
    result = {}
    for path in paths:
        for key, value in functions(root, path, port).items():
            insert(result, key, value, path)
        for key, value in types(root, path, port).items():
            insert(result, (None, *key), value, path)
    return result


LEDGER = "## Hunk ledger"


def changes(a, b):
    """One edit per maximal changed interval. Positions are one-based, with a length."""
    for op, i, j, m, n in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
        if op != "equal":
            yield f"{i+1},{j-i}", f"{m+1},{n-m}", a[i:j], b[m:n]


def line_changes(root):
    """Raw Rust lines, including regions outside declarations and the Verus additions."""
    for _, (paths, (file,)) in FILES.items():
        a = [line for path in paths for line in Path(root, path).read_text().splitlines(True)]
        b = Path(PORT, file).read_text().splitlines(True)
        for start, end, left, right in changes(a, b):
            yield f"{file} -{start}+{end}", left, right
    for file in DRIVERS:
        lines = Path(PORT, file).read_text().splitlines(True)
        yield f"{file} -1,0+1,{len(lines)}", [], lines


def digest(left, right, annotation):
    return hashlib.sha256(repr((left, right, annotation)).encode()).hexdigest()[:24]


def review(root, edits, errors):
    raw = {k: (None, a, b) for k, a, b in line_changes(root)}
    print(f"{len(edits)} declaration token hunks, {len(raw)} raw line hunks")
    if "--lines" in sys.argv:
        for key, (_, a, b) in raw.items():
            if sys.argv[-1] == "--lines" or sys.argv[-1] in key:
                print(key)
                print("".join("-" + x for x in a) + "".join("+" + x for x in b))
    expected = {**edits, **raw}
    if len(expected) != len(edits) + len(raw):
        sys.exit("ambiguous hunk")
    section = Path(AUDIT).read_text().partition(LEDGER)[2]
    for line in section.splitlines():
        if not line.startswith("| `"):
            continue
        fields = [x.strip() for x in line.strip("|").split("|")]
        key = fields[0].strip("`")
        if key not in expected or len(fields) != 4:
            errors.append(f"{key}: stale, duplicate or malformed hunk")
            continue
        allowed, left, right = expected.pop(key)
        tags = tags_in(fields[1])
        valid = allowed or {f"T{i}" for i in range(1, 16)} | {"F2"}
        if not tags or not tags <= valid or not fields[3]:
            errors.append(f"{key}: missing or inconsistent tag or explanation")
        if fields[2] != digest(left, right, fields[1]):
            errors.append(f"{key}: hunk content changed")
    for key in expected:
        errors.append(f"{key}: unaudited hunk")


def audited():
    """{function: tags, or None when it is not ported} from the tables of port-audit.md."""
    rows = {}
    for line in Path(AUDIT).read_text().split(LEDGER)[0].splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not cells[0].startswith("`"):
            continue
        for name in re.findall(r"`([^`]+)`", cells[0]):
            insert(rows, name, None if cells[1] == "not ported" else set(re.findall(r"[TF]\d+", cells[1])), AUDIT)
    return rows


def main():
    up_dir = sys.argv[1]
    show = "--show" in sys.argv
    only = sys.argv[-1] if show and sys.argv[-1] != "--show" else None
    rows, used, errors = audited(), set(), []
    # how many: as upstream, changed, only in the port, not ported; of the functions, and of the types and constants
    counts = {False: [0, 0, 0, 0], True: [0, 0, 0, 0]}
    def inventory(root, expected, dirs):
        actual = {str(p.relative_to(root)) for d in dirs for p in (Path(root) / d).rglob("*.rs")}
        for path in sorted(expected ^ actual):
            errors.append(f"{path}: {'unlisted' if path in actual else 'missing'} file")
        print(f"{len(actual)} Rust files under {Path(root).name}")

    excluded = {f"{crate}/src/{file}.rs" for crate, files in EXCLUDED.items() for file in files.split()}
    compared = {x for theirs, _ in FILES.values() for x in theirs}
    inventory(up_dir, compared | excluded, [f"{c}/src" for c in EXCLUDED])
    inventory(PORT, {x for _, ours in FILES.values() for x in ours} | set(DRIVERS), ["."])
    print(f"{len(compared)} upstream files compared, {len(excluded)} explicit exclusions")
    edits = {}
    for f, (theirs, ours) in FILES.items():
        up, port = declarations(up_dir, theirs, False), declarations(PORT, ours, True)
        for key in sorted(set(up) | set(port), key=lambda k: (k[0] is None, *map(str, k))):
            is_type = key[0] is None
            name = f"{f}: {key[1]} {key[2]}" if is_type else f"{f}: {key[0]}::{key[1]}" if key[0] else f"{f}: {key[1]}"
            a, (b, tags) = up.get(key, (None, None))[0], port.get(key, (None, set()))
            if f == "map.rs":
                tags = tags_in(Path(PORT, f).read_text())
            if a == b:
                counts[is_type][0] += 1
                if name in rows:
                    errors.append(f"{name}: has a row and does not differ")
                continue
            for start, end, left, right in changes(a or [], b or []):
                site = f"{name} -{start}+{end}"
                insert(edits, site, (tags if b else {"T14"}, left, right), name)
            used.add(name)
            if show and (only is None or only in name):
                print(f"--- {name}  tags {sorted(tags)}")
                if a and b:
                    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
                        if tag != "equal":
                            print(f"    - {' '.join(a[i1:i2])}\n    + {' '.join(b[j1:j2])}")
                else:
                    print("    upstream only" if a else "    port only", " ".join(a or b))
            if b is None:
                counts[is_type][3] += 1
                if name not in rows or rows[name] is not None:
                    errors.append(f"{name}: not in the port, and no `not ported` row")
                continue
            counts[is_type][1 if a is not None else 2] += 1
            if not tags:
                errors.append(f"{name}: differs and carries no tag")
            elif rows.get(name) != tags:
                errors.append(f"{name}: tags {sorted(tags)}, audited as {sorted(rows[name]) if rows.get(name) else rows.get(name, 'no row')}")
    print(f"{sum(counts[False])-counts[False][2]} upstream functions accounted for")
    review(up_dir, edits, errors)
    for name in sorted(set(rows) - used):
        errors.append(f"{name}: a row for no difference")
    for is_type, (verbatim, changed, own, missing) in counts.items():
        print(f"{verbatim} {'types and constants' if is_type else 'functions'} as upstream, {changed} changed, {own} only in the port, {missing} not ported")
    if errors:
        print("\n".join(errors))
        sys.exit(1)
    if any(c[0] + c[1] == 0 for c in counts.values()):
        sys.exit("nothing compared")


if __name__ == "__main__":
    main()
