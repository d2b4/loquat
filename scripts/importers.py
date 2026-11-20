#!/usr/bin/env python3
"""Counts the files that import a given file of theories/, directly or
through others, from the Require sentences of every .v file under
theories/ and audit/ (owner recommendation of 2026-11-16, item 9,
docs/process/decisions-archive.md). A batch that changes a library
file states the count (docs/process/review-checklist.md). Run by hand;
it reads sources only, so it needs no build, and it sees what dune's
.glob files miss: the audit files' Requires.

A Require sentence may run over several lines and be preceded by
"From <prefix>". Each name resolves as Rocq resolves it: to the files
whose logical name, Loquat.<path under theories/>, starts with the
prefix and ends with the name; when the exact name prefix.name exists,
to it alone. Names outside Loquat, such as Stdlib's, are skipped.
Comments and strings are removed before reading.

Usage: importers.py [--root DIR] [--list] FILE...
Each FILE is a path under theories/ or a logical name (Loquat.X.Y).
Prints, for each, the number of files that import it directly and in
all, the latter split into theories/ and audit/; with several FILEs, a
last line counts the files importing any of them. With --list, the
importers are listed after each count, a direct one marked "*".
Standard library only.
"""

import os
import re
import sys

SP = r"[ \t\n\r\f\v]"
IDENT = r"[A-Za-z_][\w']*"
QUALID = rf"{IDENT}(?:\.{IDENT})*"
REQUIRE = re.compile(
    rf"(?<![\w'.])(?:From{SP}+({QUALID}){SP}+)?Require{SP}+"
    rf"(?:(?:Import|Export){SP}+)?((?:{QUALID}{SP}*)+?)\.(?={SP}|$)")


def strip(text):
    """The text with its comments, which nest, and its strings blanked,
    newlines kept. A string inside a comment is lexed as a string, as
    Rocq lexes it, so a "*)" in it closes nothing."""
    out, depth, in_string, i, n = [], 0, False, 0, len(text)

    def blank(k):
        out.append("".join("\n" if c == "\n" else " " for c in text[i:i + k]))
        return i + k

    while i < n:
        c, two = text[i], text[i:i + 2]
        if in_string:
            if two == '""':
                i = blank(2)
            else:
                in_string = c != '"'
                i = blank(1)
        elif c == '"':
            in_string = True
            i = blank(1)
        elif two == "(*":
            depth += 1
            i = blank(2)
        elif depth and two == "*)":
            depth -= 1
            i = blank(2)
        elif depth:
            i = blank(1)
        else:
            out.append(c)
            i += 1
    return "".join(out)


def sources(root):
    """Every .v file under theories/ and audit/, by its path from root."""
    found = []
    for top in ("theories", "audit"):
        for d, subdirs, files in os.walk(os.path.join(root, top)):
            subdirs.sort()
            found += [os.path.relpath(os.path.join(d, f), root)
                      for f in sorted(files) if f.endswith(".v")]
    return found


def logical(rel):
    """The logical name of a file under theories/, or None."""
    parts = rel[:-2].split(os.sep)
    return ".".join(["Loquat"] + parts[1:]) if parts[0] == "theories" else None


def resolve(prefix, name, names):
    """The files of theories/ that `From prefix Require name` loads."""
    full = f"{prefix}.{name}" if prefix else name
    if full in names:
        return [names[full]]
    start = prefix + "." if prefix else ""
    return [f for n, f in names.items()
            if n.startswith(start) and (n == name or n.endswith("." + name))]


def graph(root):
    """For each file, the files that require it directly."""
    files = sources(root)
    names = {logical(f): f for f in files if logical(f)}
    importers = {f: set() for f in files}
    for f in files:
        with open(os.path.join(root, f), encoding="utf-8", errors="surrogateescape") as h:
            text = strip(h.read())
        for m in REQUIRE.finditer(text):
            for name in m.group(2).split():
                for g in resolve(m.group(1) or "", name, names):
                    if g != f:
                        importers[g].add(f)
    return names, importers


def closure(targets, importers):
    """The files that import any target, directly or through others."""
    seen, todo = set(), list(targets)
    while todo:
        for g in importers[todo.pop()]:
            if g not in seen:
                seen.add(g)
                todo.append(g)
    return seen - set(targets)


def main(argv):
    root, listing, args = os.getcwd(), False, []
    it = iter(argv)
    for a in it:
        if a == "--root":
            root = next(it)
        elif a == "--list":
            listing = True
        else:
            args.append(a)
    if not args:
        print(__doc__.split("\n\n")[3], file=sys.stderr)
        return 2
    names, importers = graph(root)
    targets = []
    for a in args:
        f = names.get(a, os.path.normpath(a))
        if f not in importers or not f.startswith("theories" + os.sep):
            print(f"importers: {a} is no file under theories/", file=sys.stderr)
            return 2
        targets.append(f)
    for f in targets:
        direct, every = importers[f], closure([f], importers)
        audit = sum(1 for g in every if g.startswith("audit" + os.sep))
        print(f"{f}: {len(direct)} direct, {len(every)} in all "
              f"({len(every) - audit} under theories/, {audit} under audit/)")
        if listing:
            for g in sorted(every):
                print(f"  {'*' if g in direct else ' '} {g}")
    if len(targets) > 1:
        every = closure(targets, importers)
        print(f"any of the {len(targets)}: {len(every)} importers in all, "
              f"besides the files themselves")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
