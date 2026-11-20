#!/usr/bin/env python3
"""Tests of check_standards.py and check_map.py on the trees under
scripts/check-fixtures/. Each tree is one case: a name beginning
"standards-" runs the standards check on it, and "map-" the map check.
Its expected.txt holds the check's combined output and, on its last
line, the exit status. A case's imports.txt, if any, holds rows
"<directory> <imports>..." that replace or add to the import table of
check_standards.py for that case, and its certs.txt, if any, rows
"pending <row> <column>" and "exception <row> <column> <reason>" that
replace the certificate tables of check_map.py, which are otherwise
empty for a case. A name beginning "importers-" runs importers.py on
the tree once for each line of its args.txt, with that line's
arguments, and "librefs-" runs library_refs.py likewise. Exits
non-zero if any case differs.

Usage: test_checks.py [--print CASE]. With --print, prints the output
of one case in the form of expected.txt instead of comparing it.
Standard library only.
"""

import contextlib
import difflib
import io
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import check_map  # noqa: E402
import check_standards  # noqa: E402
import importers  # noqa: E402
import library_refs  # noqa: E402

FIXTURES = os.path.join(HERE, "check-fixtures")


def output(case):
    root = os.path.join(FIXTURES, case)
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
        if case.startswith("standards-"):
            table = dict(check_standards.SYSTEM_IMPORTS)
            rows = os.path.join(root, "imports.txt")
            if os.path.exists(rows):
                for line in check_standards.read_lines(rows)[0]:
                    if line and not line.startswith("#"):
                        sys_name, _, imports = line.partition(" ")
                        table[sys_name] = imports
            status = check_standards.run(root, table)
        elif case.startswith("map-"):
            pending, exceptions = set(), {}
            rows = os.path.join(root, "certs.txt")
            if os.path.exists(rows):
                for line in check_map.read_lines(rows):
                    if line and not line.startswith("#"):
                        kind, row, col, *why = line.split()
                        if kind == "pending":
                            pending.add(f"{row} {col}")
                        else:
                            exceptions[f"{row} {col}"] = " ".join(why)
            status = check_map.run(root, pending, exceptions)
        elif case.startswith("importers-"):
            status = 0
            for line in check_standards.read_lines(os.path.join(root, "args.txt"))[0]:
                print(f"$ importers.py {line}")
                status = max(status, importers.main(["--root", root] + line.split()))
        elif case.startswith("librefs-"):
            status = 0
            for line in check_standards.read_lines(os.path.join(root, "args.txt"))[0]:
                print(f"$ library_refs.py {line}".rstrip())
                status = max(status, library_refs.main(["--root", root] + line.split()))
        else:
            raise SystemExit(f"checks: fixture {case} names no check")
    return out.getvalue() + f"status {status}\n"


def main(argv):
    if argv[:1] == ["--print"]:
        sys.stdout.write(output(argv[1]))
        return 0
    failed = 0
    cases = sorted(d for d in os.listdir(FIXTURES)
                   if os.path.isdir(os.path.join(FIXTURES, d)))
    for case in cases:
        with open(os.path.join(FIXTURES, case, "expected.txt")) as f:
            expected = f.read()
        got = output(case)
        if got != expected:
            failed += 1
            print(f"checks: fixture {case} differs from its expected.txt:", file=sys.stderr)
            sys.stderr.writelines(difflib.unified_diff(
                expected.splitlines(True), got.splitlines(True), "expected", "got"))
    if failed:
        return 1
    print(f"checks: {len(cases)} fixtures pass")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
