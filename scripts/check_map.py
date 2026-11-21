#!/usr/bin/env python3
"""Mechanical checks of docs/system-map.md against its own rules and the
audit files. Exits non-zero if any rule fails, after reporting them all.
Added by the owner's request of 2026-10-20 (backlog).

Usage: check_map.py [ROOT]. ROOT defaults to the repository that holds
this script; scripts/test_checks.py passes the trees of
scripts/check-fixtures/. Standard library only.
"""

import glob
import os
import re
import sys

MAP = "docs/system-map.md"
CELLS = "audit/cells.txt"
# The map's "Notes" rule: a row's notes stay within this many lines.
MAX_NOTE_LINES = 15
# Rows built from another row's files, each with the row it follows.
# A warning names a cell of the base row that is ahead of the row's.
INHERITS = [("D4", "D3"), ("D5", "D3")]
PROPERTIES = ["Spec", "Stab", "Safe", "Norm", "Cons", "Bound", "Dec"]
# The certificates of the Dec, Cons and Norm columns (owner requests of
# 2026-10-22 and 2026-11-16): for each column, the records of LibCert a
# certificate's type may have, and whether a present cell names exactly
# one certificate or at least one. Then the input records of LibCert a
# Dec certificate's index type may be, and the rows whose judgment is
# another directory's.
CERT_COLUMNS = {
    "Dec": (["Decider", "TypeDeciders", "PropDeciders", "PropDecidersOn"], "one"),
    "Cons": (["Consistent", "NonDegenerate", "Canonical"], "some"),
    "Norm": (["Normalizing"], "some"),
}
CERT_RECORDS = CERT_COLUMNS["Dec"][0]
# The word a Cons cell's text uses for each record of its certificates,
# and no other record's (owner request of 2026-11-16, item 4).
CERT_WORDS = {"Consistent": "consistency", "NonDegenerate": "non-degeneracy",
              "Canonical": "canonicity"}
# Present cells that fit no record of their column, each with the
# reason, which the cell's notes also give (owner request of
# 2026-11-16, item 7).
CERT_EXCEPTIONS = {}
# Present cells whose certificates a plan has yet to write; each part
# removes the cells it certifies. The plan of the owner request of
# 2026-11-16 emptied it, of the Cons and the Norm cells.
CERT_PENDING = set()
CERT_INPUTS = ["ConvTyIn", "ConvTmIn", "ConvTmWfIn"]
CERT_DIRS = "theories/Certificates"
# The states of a proved cell: present, and relative, proved but only
# relative to a hypothesis resting on a model outside Loquat, which the
# audit list, the certificate checks and the rank below treat as
# present (owner decision of 2026-11-20 on D4's and D5's Cons, item 4).
DONE = ("present", "relative")
JUDGMENT_OF = {"STLC_NbE": "STLC"}  # STLC_NbE's typing is STLC's
ORDINALS = ["first", "second", "third", "fourth"]


def read_lines(path):
    with open(path, encoding="utf-8", errors="surrogateescape") as f:
        lines = f.read().split("\n")
    if lines[-1] == "":
        lines.pop()
    return lines


def system_lines(lines):
    """The map's lines with every table row outside the numbered
    sections ("## 1. ...") blanked, so that other tables, such as the
    section "Features and their libraries", are not read as system
    rows."""
    out, numbered = [], False
    for line in lines:
        if line.startswith("## "):
            numbered = re.match(r"## [0-9]+\. ", line) is not None
        out.append("" if line.startswith("| ") and not numbered else line)
    return out


def row_key(line):
    """A table row's key: its ID (`D3`, `C1b-SNe`) or, without one, the
    directory its System cell names; None for headers and other rows.
    Also returns the row's cells, split at "|"."""
    cells = line.split("|")
    first = cells[1] if len(cells) > 1 else ""
    if re.fullmatch(r" (System|Column|---|Spec|Stab|Safe|Norm|Cons|Bound|Dec) ", first):
        return None, cells
    m = re.match(r" ([A-Z][0-9A-Za-z-]*)\.", first)
    if m:
        return m.group(1), cells
    m = re.search(r"`([A-Za-z0-9_]+)/`", first)
    return (m.group(1) if m else None), cells


def row_dirs(lines):
    """Each row's directory, the first that its System cell names."""
    dirs = {}
    for line in lines:
        if line.startswith("| "):
            key, cells = row_key(line)
            m = re.search(r"`([A-Za-z0-9_]+)/`", cells[1])
            if key is not None and m:
                dirs[key] = m.group(1)
    return dirs


def stated_type(text):
    """The type a definition states: from its first ":" outside
    brackets to its ":=" or its closing ".", outside brackets."""
    depth, start = 0, None
    for i, c in enumerate(text):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and start is None and c == ":" and text[i + 1] != "=":
            start = i + 1
        elif depth == 0 and start is not None and (
                text.startswith(":=", i) or (c == "." and text[i + 1:i + 2] in ("", " ", "\n"))):
            return text[start:i]
    return None


def certificate(root, entry):
    """The type stated by the certificate [entry] names, with the
    Import lines of the Module it sits in; None if not found."""
    parts = entry.split(".")
    if len(parts) < 4 or parts[:2] != ["Loquat", "Certificates"]:
        return None
    path = os.path.join(root, CERT_DIRS, parts[2] + ".v")
    if not os.path.exists(path):
        return None
    text = "\n".join(read_lines(path))
    modules, name = parts[3:-1], parts[-1]
    imports = ""
    for mod in modules:
        m = re.search(rf"^Module {re.escape(mod)}\.\n(.*?)^End {re.escape(mod)}\.", text, re.S | re.M)
        if not m:
            return None
        text = m.group(1)
        imports += " ".join(re.findall(r"^Import [^.]*(?:\.[A-Za-z][^.]*)*\.", text, re.M))
    m = re.search(rf"^Definition {re.escape(name)}\b(.*)", text, re.S | re.M)
    ty = stated_type(m.group(1)) if m else None
    return None if ty is None else (" ".join(ty.split()), imports)


def feature_files(lines):
    """Each path in the library column of the map's table
    "Features and their libraries": every backticked text in that cell
    with a "/" in it, a path under theories/. A path ending in "/" names
    a directory, and one with "*" a family of files (the table's
    preamble); a backticked text without "/" is a name, not a path."""
    out, inside = [], False
    for line in lines:
        if line.startswith("## "):
            inside = line.strip() == "## Features and their libraries"
        elif inside and line.startswith("| "):
            cells = line.split("|")
            if len(cells) < 5 or cells[1].strip() in ("Feature", "---"):
                continue
            for path in re.findall(r"`([^`]*/[^`]*)`", cells[3]):
                out.append(path)
    return out


def map_cells(lines):
    """Each cell's state, by "<row key> <property>"."""
    state = {}
    for line in lines:
        if not line.startswith("| "):
            continue
        key, cells = row_key(line)
        if key is None:
            continue
        for i, prop in enumerate(PROPERTIES):
            cell = cells[i + 2].lstrip(" ") if i + 2 < len(cells) else ""
            state[f"{key} {prop}"] = re.split(r"[ (]", cell)[0]
    return state


def cell_texts(lines):
    """Each cell's whole text, keyed as in map_cells."""
    texts = {}
    for line in lines:
        if not line.startswith("| "):
            continue
        key, cells = row_key(line)
        if key is None:
            continue
        for i, prop in enumerate(PROPERTIES):
            texts[f"{key} {prop}"] = cells[i + 2].strip() if i + 2 < len(cells) else ""
    return texts


def note_lines(lines):
    """Each row's key with its lines of notes, in map order. A note
    bullet belongs to the row it starts by naming (the longest key that
    matches); to the row of the bullet before when it starts "Its"; to
    the first, second, ... row of its section when it starts "In the
    first row" or "The second row"; and, in a section with one row, to
    that row when it starts "The row". Other bullets are the section's."""
    order, notes = [], {}
    section = []          # the rows of the current section
    last = ""             # the owner of the bullet before
    bullet, count = "", 0

    def flush():
        nonlocal last, count
        if count == 0:
            return
        text = bullet.removeprefix("- ").replace("`", "")
        owner = ""
        ordinal = re.match(r"(In the|The) (first|second|third|fourth) row", text)
        if re.match(r"Its[^A-Za-z]", text):
            owner = last
        elif re.match(r"The row[^A-Za-z]", text) and len(section) == 1:
            owner = section[0]
        elif ordinal:
            for j, word in enumerate(ORDINALS):
                if word + " row" in text:
                    owner = section[j] if j < len(section) else ""
        else:
            for k in section:
                if (text.startswith(k) and len(k) > len(owner)
                        and not re.match(r"[A-Za-z0-9_-]", text[len(k):len(k) + 1])):
                    owner = k
        if owner:
            notes[owner] = notes.get(owner, 0) + count
            last = owner
        count = 0

    for line in lines:
        if line.startswith("## "):
            flush()
            section, last = [], ""
        elif line.startswith("| "):
            flush()
            key, _ = row_key(line)
            if key is not None:
                section.append(key)
                order.append(key)
        elif line.startswith("- "):
            flush()
            bullet, count = line, 1
        elif line.startswith("  ") and count > 0:
            count += 1
        else:
            flush()
    flush()
    return [(k, notes.get(k, 0)) for k in order]


def run(root, pending=None, exceptions=None):
    """Check the map under [root]; [pending] and [exceptions] replace
    CERT_PENDING and CERT_EXCEPTIONS, as a fixture's certs.txt does."""
    pending = CERT_PENDING if pending is None else pending
    exceptions = CERT_EXCEPTIONS if exceptions is None else exceptions
    ok = True

    def report(msg):
        nonlocal ok
        print(f"map: {msg}", file=sys.stderr)
        ok = False

    def warn(msg):
        print(f"map: warning: {msg}", file=sys.stderr)

    all_lines = read_lines(os.path.join(root, MAP))
    lines = system_lines(all_lines)

    # Every library file that the features table names exists under
    # theories/ (owner's recommendations of 2026-11-16, item 10): a
    # file, a directory, or a family "X*.v" with at least one member.
    for path in feature_files(all_lines):
        full = os.path.join(root, "theories", path)
        if path.endswith("/"):
            found = os.path.isdir(full)
        elif "*" in path:
            found = any(os.path.isfile(f) for f in glob.glob(full))
        else:
            found = os.path.isfile(full)
        if not found:
            report(f"the features table names theories/{path}, which the tree does not have")

    # Notes rule (system-map.md, "Notes").
    for key, n in note_lines(lines):
        if n > MAX_NOTE_LINES:
            report(f"row {key} has {n} lines of notes (limit {MAX_NOTE_LINES})")

    # Every present or relative cell but Spec names audit entries that
    # exist (system-map.md, "States"), and every line of the cells file
    # names a present, relative or partial cell.
    state = map_cells(lines)
    texts = cell_texts(lines)
    audited = set()
    for f in glob.glob(os.path.join(root, "audit", "*.v")):
        for line in read_lines(f):
            m = re.fullmatch(r"Print Assumptions ([^ ]+)\.", line)
            if m:
                audited.add(m.group(1))
    named = set()
    cell_entries = {}
    for line in read_lines(os.path.join(root, CELLS)):
        if line == "" or line.startswith("#"):
            continue
        words = line.split(maxsplit=2)
        key, prop, entries = (words + ["", "", ""])[:3]
        cell = f"{key} {prop}"
        cell_entries.setdefault(cell, []).extend(entries.split())
        s = state.get(cell, "")
        if s in DONE + ("partial",):
            named.add(cell)
        elif s == "":
            report(f"{CELLS} names {cell}, which the map does not have")
        else:
            report(f"{CELLS} names {cell}, which the map says is {s}")
        if not entries:
            report(f"{CELLS} names {cell} without an audit entry")
        for e in entries.split():
            if e not in audited:
                report(f"{CELLS} names {e} for {cell}, which no audit file prints")
            if e.rpartition(".")[2].startswith("_"):
                report(f"{CELLS} names {e} for {cell}, whose last name starts with _")
        # A line's certificates come first (owner request of 2026-11-16,
        # item 6).
        kinds = [e.startswith("Loquat.Certificates.") for e in entries.split()]
        if kinds != sorted(kinds, reverse=True):
            report(f"{CELLS} names {cell}'s certificates after another entry")
    for cell, s in state.items():
        if s in DONE and not cell.endswith(" Spec") and cell not in named:
            report(f"{cell} is {s}, but {CELLS} names no audit entry for it")

    # A present or relative Dec cell names one certificate, and a Cons or Norm cell
    # at least one, whose stated type is a record of LibCert for its
    # column, over its own system's judgment; a Dec certificate is
    # indexed only by an input record of LibCert (owner requests of
    # 2026-10-22 and 2026-11-16).
    dirs = row_dirs(lines)
    for cell in sorted(c for c, s in state.items() if s in DONE):
        key, _, col = cell.rpartition(" ")
        if col not in CERT_COLUMNS or cell in exceptions:
            continue
        records, count = CERT_COLUMNS[col]
        certs = [e for e in cell_entries.get(cell, []) if e.startswith("Loquat.Certificates.")]
        if cell in pending:
            if certs:
                report(f"{cell} names a certificate, but is still pending")
            continue
        if count == "one" and len(certs) != 1:
            report(f"{cell} names {len(certs)} certificates in {CELLS}, not one")
            continue
        if not certs:
            report(f"{cell} names no certificate in {CELLS}")
        heads = set()
        for cert in certs:
            found = certificate(root, cert)
            if found is None:
                report(f"{cell}'s certificate {cert} states no type in {CERT_DIRS}")
                continue
            ty, imports = found
            head = ty.split()[0] if ty else ""
            heads.add(head)
            if head not in records:
                report(f"{cell}'s certificate has type {head}, not a {col} record of LibCert")
            d = JUDGMENT_OF.get(key, dirs.get(key, key))
            if not re.search(rf"\bLoquat\.{re.escape(d)}\.", ty + " " + imports):
                report(f"{cell}'s certificate does not name a judgment of {d}")
            if col != "Dec":
                continue
            # Given domains may restrict well-formedness and typing to a
            # fragment, as PropDeciders' do, but not conversion.
            if head == "PropDecidersOn" and not (
                "(fun _ _ _ => True)" in ty and "(fun _ _ _ _ => True)" in ty
            ):
                report(f"{cell}'s certificate restricts the inputs of conversion")
            for idx in re.findall(r"\bI := *\(?([A-Za-z_.@]+)", ty):
                if idx not in CERT_INPUTS:
                    report(f"{cell}'s certificate is indexed by {idx}, not an input record of LibCert")
            if re.search(r"@ *(?:\w+\.)*(?:" + "|".join(CERT_RECORDS) + r")\b", ty) or "{|" in ty:
                report(f"{cell}'s certificate gives its index type with @ or a record pattern")
        if col == "Cons":
            for record, word in CERT_WORDS.items():
                said = re.search(rf"\b{word}\b", texts.get(cell, ""))
                if record in heads and not said:
                    report(f"{cell} has a {record} certificate, but its text does not say {word}")
                elif said and certs and record not in heads:
                    report(f"{cell} says {word}, but names no {record} certificate")
    for cell in sorted(set(pending) | set(exceptions)):
        if state.get(cell) not in DONE:
            report(f"{cell} is in a certificate table, but the map says it is {state.get(cell, 'absent')}")

    # Inheriting rows (warnings only).
    rank = {"present": 2, "relative": 2, "partial": 1}
    for row, base in INHERITS:
        for prop in PROPERTIES:
            b = state.get(f"{base} {prop}") or "absent"
            r = state.get(f"{row} {prop}") or "absent"
            if r != "n/a" and rank.get(b, 0) > rank.get(r, 0):
                warn(f"{row}'s {prop} is {r}, behind {base}'s ({b}), which {row} is built from")

    if ok:
        print(f"map: {len(state)} cells checked, no violations")
    return 0 if ok else 1


if __name__ == "__main__":
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    sys.exit(run(sys.argv[1] if len(sys.argv) > 1 else here))
