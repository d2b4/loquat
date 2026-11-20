#!/usr/bin/env python3
"""Counts how the systems use each library, from dune's .glob files:
the counts of part (p6)'s checkpoint report in
docs/plans/cubical-reuse.md (owner recommendation of 2026-11-16, item
11, docs/process/decisions-archive.md). Run by hand after `make`; it
reads the .glob files under _build/default/theories, so it sees only
what the last build compiled.

A library is a directory of theories/ whose name begins "Lib". A
system is any other directory but Certificates/, a translation (a name
with "_to_") and the feature pilot's products (FeaturePilot_*), whose
uses of LibCubical are the pilot's own. A library's constants are its
files' definitions of every kind but binders, section variables,
notations and sections: definitions, lemmas, inductive types and
records, their constructors, projections and schemes, instances,
abbreviations, module-type fields, modules and module types. Its
lemmas are those of kind Lemma or Theorem (".glob" kind "prf"). A
constant is referenced by a system when a file of that system names it;
uses through a notation or a tactic, and through a functor's Include
(which the .glob file records as the including module's own names),
are not counted.

For each library, prints the constants referenced by two or more
systems, by one and by none, how many of the last are declared in a
module, a module type or a functor (reached, if at all, through an
Include), and the same three counts for its lemmas. Then, the
bound on the system lemmas whose statement repeats a library lemma's:
the system lemmas named as a lemma of that library, per system, and how
many of them are in a file that references a library lemma of their
name (restatements and instantiations). Whether two statements agree is
not checked: that needs Rocq.

Usage: library_refs.py [--root DIR] [--list LIB]
With --list, the system lemmas named as a lemma of LIB are listed, as
"<system file> <name>", marked "*" when their file references the
library lemma of their name.
Standard library only.
"""

import os
import sys

SKIP_KINDS = {"binder", "var", "not", "sec"}


def directory(logical):
    """The directory under theories/ of a logical file name, or None."""
    parts = logical.split(".")
    return parts[1] if len(parts) > 2 and parts[0] == "Loquat" else None


def is_system(d):
    return not (d.startswith("Lib") or d == "Certificates" or "_to_" in d
                or d.startswith("FeaturePilot_"))


def read_globs(root):
    """Per file: its logical name, its definitions (kind, module path,
    name) and its references (file, module path, name)."""
    top = os.path.join(root, "_build", "default", "theories")
    files = []
    for d, subdirs, names in os.walk(top):
        subdirs.sort()
        for f in sorted(names):
            if not f.endswith(".glob"):
                continue
            logical, defs, refs = None, [], set()
            with open(os.path.join(d, f), encoding="utf-8", errors="surrogateescape") as h:
                for line in h:
                    w = line.split()
                    if not w or w[0] == "DIGEST":
                        continue
                    if w[0].startswith("F") and len(w) == 1:
                        logical = w[0][1:]
                    elif w[0].startswith("R") and len(w) == 5:
                        refs.add((w[1], w[2], w[3]))
                    elif len(w) == 4 and w[0] not in SKIP_KINDS:
                        defs.append((w[0], w[2], w[3]))
            if logical and directory(logical):
                files.append((logical, defs, refs))
    return files


def count(systems_of):
    """Of a map from keys to sets of systems: by two or more, one, none."""
    n = [0, 0, 0]
    for s in systems_of.values():
        n[0 if len(s) >= 2 else 1 if s else 2] += 1
    return n


def main(argv):
    root, listing = os.getcwd(), None
    it = iter(argv)
    for a in it:
        if a == "--root":
            root = next(it)
        elif a == "--list":
            listing = next(it)
        else:
            print(__doc__.split("\n\n")[3], file=sys.stderr)
            return 2
    files = read_globs(root)
    if not files:
        print("library_refs: no .glob files under _build/default/theories; run make",
              file=sys.stderr)
        return 2
    libs = sorted({directory(f) for f, _, _ in files if directory(f).startswith("Lib")})
    if listing is not None and listing not in libs:
        print(f"library_refs: {listing} is no library", file=sys.stderr)
        return 2
    consts, lemmas = {lib: {} for lib in libs}, {lib: {} for lib in libs}
    for f, defs, _ in files:
        lib = directory(f)
        if lib in consts:
            for kind, mod, name in defs:
                consts[lib][(f, mod, name)] = set()
                if kind == "prf":
                    lemmas[lib][(f, mod, name)] = consts[lib][(f, mod, name)]
    owner = {key: lib for lib in libs for key in consts[lib]}
    systems = sorted({directory(f) for f, _, _ in files if is_system(directory(f))})
    for f, _, refs in files:
        if is_system(directory(f)):
            for key in refs:
                if key in owner:
                    consts[owner[key]][key].add(directory(f))
    print(f"Systems: {len(systems)} directories of theories/.")
    print("Constants of each library referenced by two or more systems, by one, "
          "by none; then its lemmas:")
    for lib in libs:
        c, m = count(consts[lib]), count(lemmas[lib])
        inner = sum(1 for (_, mod, _), s in consts[lib].items() if mod != "<>" and not s)
        print(f"  {lib}: {c[0]}, {c[1]}, {c[2]} of {sum(c)}, {inner} of the last "
              f"in a module; lemmas {m[0]}, {m[1]}, {m[2]} of {sum(m)}")
    print("System lemmas named as a lemma of each library, per system, and "
          "of them those whose file references a library lemma of their name:")
    for lib in libs:
        names = {name for (_, _, name) in lemmas[lib]}
        per, referring, listed = {}, 0, []
        for f, defs, refs in files:
            sys_name = directory(f)
            if not is_system(sys_name):
                continue
            used = {key[2] for key in refs if key in lemmas[lib]}
            for kind, _, name in defs:
                if kind == "prf" and name in names:
                    per[sys_name] = per.get(sys_name, 0) + 1
                    referring += name in used
                    listed.append(f"  {'*' if name in used else ' '} {f} {name}")
        total = sum(per.values())
        parts = ", ".join(f"{s} {n}" for s, n in sorted(per.items()))
        print(f"  {lib}: {total}" + (f" ({parts})" if parts else "")
              + f"; {referring} reference it")
        if lib == listing:
            print("\n".join(listed))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
