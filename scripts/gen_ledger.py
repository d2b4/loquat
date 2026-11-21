#!/usr/bin/env python3
"""Generate the rows of the source ledger from the files' headers.

The ledger (docs/sources/ledger.md) has one file per system under
docs/sources/ledger/, and in each file one section per directory, headed
"## <Dir>", the directory under theories/ ("## Audit" for audit/). Each
section keeps its preamble, the text between its heading and its table,
and its table is generated: one row per .v file of the directory that
git tracks, in path order,

    | `<path>` | <kind> | <source> |

where <path> is the file's path under theories/ (for audit/, with the
prefix audit/), <source> is the text of its header's Source: paragraph,
and <kind> is adapted or ported when that text begins "Adapted from" or
"Ported from", and written otherwise (owner decision of 2026-11-20 on
the ledger, option (a)). Any text after a section's table is dropped;
git keeps it.

    python3 scripts/gen_ledger.py          rewrite the ledger files
    python3 scripts/gen_ledger.py --check  fail if a ledger file differs
                                           from what would be generated,
                                           or a directory has no section
"""

import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEDGER = os.path.join(ROOT, "docs", "sources", "ledger")
TABLE_HEAD = "| File | Kind | Follows |\n| --- | --- | --- |\n"


def tracked_files():
    out = subprocess.run(["git", "-C", ROOT, "ls-files", "theories/*.v", "audit/*.v"],
                         capture_output=True, text=True, check=True).stdout
    return sorted(out.split())


def header(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as fh:
        text = fh.read()
    if not text.startswith("(**"):
        return ""
    end = text.find("*)")
    return text[:end] if end >= 0 else ""


def source_of(path):
    m = re.search(r"Source:(.*?)(\n[ \t]*\n|$)", header(path), re.S)
    return " ".join(m.group(1).split()) if m else ""


def row(path):
    source = source_of(path)
    if source.startswith("Adapted from"):
        kind = "adapted"
    elif source.startswith("Ported from"):
        kind = "ported"
    else:
        kind = "written"
    name = path[len("theories/"):] if path.startswith("theories/") else path
    cell = source.replace("|", "\\|") if source else "—"
    return f"| `{name}` | {kind} | {cell} |\n"


def section_dir(heading):
    return "audit" if heading == "Audit" else os.path.join("theories", heading)


def generate(text, rows_of):
    """The ledger file's text with each section's table generated."""
    out, missing = [], []
    lines = text.splitlines(keepends=True)
    i = 0
    while i < len(lines):
        line = lines[i]
        out.append(line)
        i += 1
        if not line.startswith("## "):
            continue
        heading = line[3:].strip()
        # The preamble: up to the table, or to the next section.
        while i < len(lines) and not lines[i].startswith("| File |") \
                and not lines[i].startswith("## "):
            out.append(lines[i])
            i += 1
        # Drop the old table and any text after it, to the next section.
        while i < len(lines) and not lines[i].startswith("## "):
            i += 1
        while out and out[-1].strip() == "":
            out.pop()
        out.append("\n")
        out.append(TABLE_HEAD)
        out.extend(rows_of(section_dir(heading)))
        if i < len(lines):
            out.append("\n")
    return "".join(out)


def main():
    check = "--check" in sys.argv[1:]
    files = tracked_files()
    by_dir = {}
    for f in files:
        d = "audit" if f.startswith("audit/") else "/".join(f.split("/")[:2])
        by_dir.setdefault(d, []).append(f)
    seen, failures = set(), []

    def rows_of(d):
        seen.add(d)
        return [row(f) for f in by_dir.get(d, [])]

    for name in sorted(os.listdir(LEDGER)):
        if not name.endswith(".md"):
            continue
        p = os.path.join(LEDGER, name)
        with open(p, encoding="utf-8") as fh:
            old = fh.read()
        new = generate(old, rows_of)
        if new != old:
            if check:
                failures.append(f"ledger: docs/sources/ledger/{name} differs from "
                                "the files' headers; run python3 scripts/gen_ledger.py")
            else:
                with open(p, "w", encoding="utf-8") as fh:
                    fh.write(new)
    for d in sorted(set(by_dir) - seen):
        failures.append(f"ledger: {d}/ has no section '## {os.path.basename(d) if d != 'audit' else 'Audit'}' "
                        "in a file under docs/sources/ledger/")
    for msg in failures:
        print(msg, file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
