#!/usr/bin/env python3
"""Mechanical checks for docs/standards/. Each rule names the standard it
enforces. Exits non-zero if any rule fails, after reporting them all.

Usage: check_standards.py [ROOT]. ROOT defaults to the repository that
holds this script; scripts/test_checks.py passes the trees of
scripts/check-fixtures/. Standard library only.
"""

import locale
import os
import re
import sys

MAX_LINES = 250
# License names a file header may declare (standards: licensing.md).
LICENSE_ALLOWED = r"MIT|Apache-2\.0"
# Systems, libraries and translations, and the other directories each
# may import (standards: systems-and-layers.md). Every directory under
# theories/ must appear.
SYSTEM_IMPORTS = {
    "STLC": "LibSteps LibRen",
    "SystemT": "LibSteps LibRen",
    "STLC_Intrinsic": "LibSteps",
    "STLC_Scoped": "LibSteps",
    "STLC_NbE": "STLC",
    "SystemF": "LibSteps LibRen",
    "Linear": "LibRen",
    "Graded": "LibSteps LibGrades LibRen",
    "Fuzz": "LibSteps LibGrades LibRen",
    "NumFuzz": "Fuzz LibSteps LibGrades LibRen",
    "Cost": "LibSteps LibRen",
    "AARA": "LibRen",
    "Session": "LibSteps LibRen",
    "LibSteps": "",
    "LibGrades": "",
    "LibRen": "",
    "LibLogRel": "",
    "MLTT": "LibLogRel",
    "MLTTSigmaId": "LibLogRel",
    "MLTTUniverses": "LibLogRel",
    "MLTTUnivalence": "MLTTUniverses LibLogRel",
    "MLTTTarget": "LibLogRel",
    "MLTTSigmaId_WeakJ": "LibLogRel",
    "MLTTSigmaId_WeakJ_to_MLTTSigmaId": "MLTTSigmaId_WeakJ MLTTSigmaId LibLogRel",
    "CartesianInterval": "",
    "LibCubical": "LibRen",
    "CartesianPaths": "CartesianInterval LibCubical LibRen",
    "CartesianPaths_SNe": "CartesianPaths CartesianInterval",
    "CartesianPiSigma": "CartesianInterval LibCubical LibRen",
    "CartesianGlue": "CartesianInterval LibCubical LibRen",
    "CartesianGlue_Plain": "CartesianGlue CartesianInterval LibRen",
    "CartesianCircle": "CartesianInterval LibCubical LibRen",
    "CartesianUniverses": "CartesianInterval LibCubical LibRen",
    "CartesianUniverses_SNe": "CartesianUniverses CartesianInterval LibRen",
    "LibCert": "",
    "Certificates": "LibCert STLC SystemT STLC_Intrinsic STLC_Scoped STLC_NbE SystemF Linear Graded Fuzz NumFuzz Cost AARA Session LibGrades MLTT MLTTSigmaId MLTTSigmaId_WeakJ MLTTUniverses MLTTUnivalence MLTTTarget CartesianInterval CartesianPaths CartesianPaths_SNe CartesianPiSigma CartesianGlue CartesianGlue_Plain CartesianCircle CartesianUniverses_SNe",
}

EXCEPTIONS = "scripts/duplicate-exceptions.txt"

# The whitespace of POSIX [[:space:]], which the shell version matched.
SP = r"[ \t\n\r\f\v]"


def collated(names):
    """Sorted as sort(1) sorts in the current locale."""
    return sorted(names, key=lambda s: (locale.strxfrm(s), s))


def read_lines(path):
    """The lines of a file, without their newlines, and its newline count."""
    with open(path, encoding="utf-8", errors="surrogateescape") as f:
        text = f.read()
    lines = text.split("\n")
    if lines[-1] == "":
        lines.pop()
    return lines, text.count("\n")


def v_files(root):
    found = []
    for top in ("theories", "audit"):
        for d, subdirs, files in os.walk(os.path.join(root, top)):
            found += [os.path.relpath(os.path.join(d, f), root)
                      for f in files if f.endswith(".v")]
    return collated(found)


class Checker:
    def __init__(self, root, system_imports):
        self.root = root
        self.imports = {k: v.split() for k, v in system_imports.items()}
        self.ok = True

    def report(self, msg):
        print(f"standards: {msg}", file=sys.stderr)
        self.ok = False

    def warn(self, msg):
        # A warning is printed but does not fail the check.
        print(f"standards: warning: {msg}", file=sys.stderr)

    def path(self, rel):
        return os.path.join(self.root, rel)

    # The per-file checks (file-layout.md, licensing.md, proofs.md).
    # Returns the file's body for the copy check: no header, imports or
    # blank lines.
    def check_file(self, f):
        lines, newlines = read_lines(self.path(f))
        # Top-level docstring on line 1 (file-layout.md).
        if not (lines and lines[0].startswith("(**")):
            self.report(f"{f} does not start with a (** ... *) docstring")

        # File size guideline, a warning only (file-layout.md); as wc -l,
        # a last line without a newline is not counted.
        if newlines > MAX_LINES:
            self.warn(f"{f} has {newlines} lines (guideline {MAX_LINES}; "
                      "split by subject, never compress)")

        # Header fields (file-layout.md). The header runs to the first
        # line that closes a comment.
        header = []
        for line in lines:
            header.append(line)
            if "*)" in line:
                break
        else:
            header = []
        for field in ("Source", "System", "Dependencies"):
            if not any(re.search(rf"(^|[ \t\n\r\f\v.]){field}:", h) for h in header):
                self.report(f"{f} header has no '{field}:' field")
        if not any(re.match(rf" *License: ({LICENSE_ALLOWED})", h) for h in header):
            self.report(f"{f} header has no 'License:' line naming one of: "
                        f"{LICENSE_ALLOWED}")

        # The header names every module the file imports (file-layout.md).
        if f.startswith("theories/") and any("Dependencies:" in h for h in header):
            self.check_dependencies(f, lines, header)

        # Apache-2.0 files name an existing notice and say what changed
        # (licensing.md).
        if any(re.match(r" *License: Apache-2\.0", h) for h in header):
            notice = ""
            for h in header:
                m = re.search(r"docs/sources/licenses/[A-Za-z0-9._-]+", h)
                if m:
                    notice = m.group(0).removesuffix(".")
                    break
            if not (notice and os.path.isfile(self.path(notice))):
                self.report(f"{f} is Apache-2.0 but its header names no existing "
                            "notice in docs/sources/licenses/")
            if not any(re.match(r" *Changes:", h) for h in header):
                self.report(f"{f} is Apache-2.0 but its header has no 'Changes:' line")

        # No axioms or parameters in theories/ (proofs.md).
        if f.startswith("theories/") and any(
                re.match(r" *(Axiom|Axioms|Parameter|Parameters|Conjecture) ", l)
                for l in lines):
            self.report(f"{f} declares an axiom or parameter")
        # Admitted only with the stuck marker (proofs.md).
        if (any("Admitted." in l for l in lines)
                and not any("TODO: stuck" in l for l in lines)):
            self.report(f"{f} uses Admitted without a 'TODO: stuck' marker")
        # Every Defined says on its line why it stays transparent (proofs.md).
        if any(not re.match(r" +\(\*", rest)
               for l in lines for rest in l.split("Defined.")[1:]):
            self.report(f"{f} has a Defined. with no comment after it on its line")
        # No trailing whitespace or tabs (file-layout.md).
        if any(re.search(rf"{SP}$", l) for l in lines):
            self.report(f"{f} has trailing whitespace")
        if any("\t" in l for l in lines):
            self.report(f"{f} contains a tab")

        # An import sentence may run over several lines; it is dropped
        # through the period that ends it.
        body = []
        in_header = bool(lines) and lines[0].startswith("(**")
        in_import = False
        for line in lines:
            if in_header:
                in_header = "*)" not in line
                continue
            if in_import or re.match(rf"(From|Require|Import|Export){SP}", line):
                in_import = not re.search(rf"\.({SP}|$)", line)
                continue
            if re.fullmatch(rf"{SP}*", line):
                continue
            body.append(line)
        return "".join(l + "\n" for l in body)

    # Dependencies (file-layout.md): each module of a "From <prefix>
    # Require" sentence of a file under theories/ is named in its header's
    # Dependencies: paragraph, which runs to a blank line or the next
    # field. For Loquat.<prefix>, the module is named by its full name
    # <prefix>.<module>; by ".<last>" after a full name, which stands for
    # that name with its last component replaced; or by a directory
    # containing it, given as a name or as "every file in <directory>".
    # Any other prefix, such as Stdlib, Equations or Ltac2, is named by
    # its first component.
    def check_dependencies(self, f, lines, header):
        text = []
        for h in header:
            if text:
                if re.fullmatch(rf"{SP}*", h) or re.match(r" *[A-Z][a-z]+:", h):
                    break
                text.append(h)
            elif "Dependencies:" in h:
                text.append(h.split("Dependencies:", 1)[1])
        text = " ".join(text).split("*)")[0]
        names, prev = set(), None
        for m in re.finditer(r"(?<![A-Za-z0-9_.])\.?[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*", text):
            n = m.group(0)
            if n.startswith("."):
                if prev is None:
                    continue
                n = prev.rsplit(".", 1)[0] + n
            n = n.removeprefix("Loquat.")
            names.add(n)
            if "." in n:
                prev = n
        dirs = [n for n in names
                if os.path.isdir(self.path(os.path.join("theories", *n.split("."))))]
        after = "\n".join(lines[len(header):])
        for m in re.finditer(rf"(?m)^{SP}*From{SP}+([A-Za-z0-9_.]+){SP}+Require"
                             rf"{SP}+((Import|Export){SP}+)?([^.]*(\.[A-Za-z0-9_][^.]*)*)\.",
                             after):
            prefix = m.group(1)
            if not prefix.startswith("Loquat."):
                top = prefix.split(".")[0]
                if top not in names:
                    self.report(f"{f} imports from {top}, which its header's "
                                "Dependencies: does not name")
                continue
            for mod in m.group(4).split():
                full = prefix.removeprefix("Loquat.") + "." + mod
                if full not in names and not any(full.startswith(d + ".") for d in dirs):
                    self.report(f"{f} imports {full}, which its header's "
                                "Dependencies: does not name")

    # Import table (systems-and-layers.md): a directory imports only
    # itself and the directories its row lists. A library (prefix Lib)
    # lists only libraries, and no row lists a translation (infix _to_).
    def check_imports(self, systems):
        for sys_name in sorted(self.imports):
            for other in self.imports[sys_name]:
                if "_to_" in other:
                    self.report(f"row {sys_name} lists the translation {other}")
                if sys_name.startswith("Lib") and not other.startswith("Lib"):
                    self.report(f"library {sys_name} lists {other}, which is not a library")
        for sys_name in systems:
            if sys_name not in self.imports:
                self.report(f"theories/{sys_name} has no row in SYSTEM_IMPORTS")
                continue
            top = os.path.join("theories", sys_name)
            for d, subdirs, files in sorted(os.walk(self.path(top))):
                for name in sorted(files):
                    full = os.path.join(d, name)
                    if os.path.islink(full):
                        continue
                    f = os.path.relpath(full, self.root)
                    for n, line in enumerate(read_lines(full)[0], 1):
                        # The last "From Loquat.<name>" on the line, or,
                        # with no name after it, the line as grep -n
                        # prints it.
                        if "From Loquat." not in line:
                            continue
                        rest = line.rsplit("From Loquat.", 1)[1]
                        m = re.match(r"[A-Za-z0-9_]+", rest)
                        other = m.group(0) if m else f"{f}:{n}:{line}"
                        if other != sys_name and other not in self.imports[sys_name]:
                            self.report(f"{f} (system {sys_name}) imports from Loquat.{other}")

    # Every adapted source's notice exists (licensing.md).
    def check_notices(self):
        if not os.path.isfile(self.path("NOTICE")):
            return
        with open(self.path("NOTICE"), encoding="utf-8", errors="surrogateescape") as f:
            for m in re.finditer(r"docs/sources/licenses/([^ ,;)\n]+)", f.read()):
                if not os.path.isfile(self.path(m.group(0))):
                    self.report(f"NOTICE names docs/sources/licenses/{m.group(1)}, "
                                "which is missing")

    # Ledger rows (file-layout.md): each file under theories/ is named,
    # as `<System>/<File>.v` in backquotes, in some file under
    # docs/sources/ledger/.
    def check_ledger(self, vfiles):
        named = set()
        for d, _, files in os.walk(self.path(os.path.join("docs", "sources", "ledger"))):
            for name in files:
                for line in read_lines(os.path.join(d, name))[0]:
                    named.update(re.findall(r"`([^`]+\.v)`", line))
        for f in vfiles:
            parts = f.split(os.sep)
            if parts[0] == "theories" and "/".join(parts[1:]) not in named:
                self.report(f"{f} has no row in docs/sources/ledger/")

    # Plans hold open work only (selecting-work.md, owner request of
    # 2026-11-05): a line of docs/plans/*.md that says a part landed
    # fails, but for the sentence pointing to git log.
    def check_plans(self):
        d = self.path(os.path.join("docs", "plans"))
        if not os.path.isdir(d):
            return
        for name in sorted(os.listdir(d)):
            if not name.endswith(".md"):
                continue
            rel = os.path.join("docs", "plans", name)
            for n, line in enumerate(read_lines(os.path.join(d, name))[0], 1):
                if re.search(r"\blanded\b", line, re.IGNORECASE) and "git log" not in line:
                    self.report(f"{rel}:{n} says a part landed: delete the part and let "
                                "the commit message record it")

    # Duplicates (systems-and-layers.md): a declaration name defined in
    # two files of one directory, or two files of theories/ identical
    # apart from their headers and imports, fails unless the exceptions
    # file lists it with a reason; a listed exception that no longer
    # occurs, or one with no reason, fails too. A file with nothing after
    # its imports only re-exports, and is no copy.
    def check_duplicates(self, systems, bodies):
        listed = {}
        for line in read_lines(self.path(EXCEPTIONS))[0]:
            if line == "" or line.startswith("#"):
                continue
            words = line.split(maxsplit=3)
            kind, a, b = (words + ["", "", ""])[:3]
            key = f"{kind} {a} {b}"
            listed.setdefault(key, False)
            if len(words) < 4:
                self.report(f"{EXCEPTIONS} lists '{key}' with no reason")

        def is_listed(key):
            if key in listed:
                listed[key] = True
                return True
            return False

        for sys_name in systems:
            files = {}
            for d, subdirs, names in os.walk(self.path(os.path.join("theories", sys_name))):
                for n in names:
                    if n.endswith(".v"):
                        f = os.path.relpath(os.path.join(d, n), self.root)
                        for name in declarations(read_lines(self.path(f))[0]):
                            files.setdefault(name, set()).add(f)
            for name in sorted(files):
                if len(files[name]) > 1 and not is_listed(f"name {sys_name} {name}"):
                    lines = collated(f"{name}\t{f}" for f in files[name])
                    where = "".join(" " + l.split("\t", 1)[1] for l in lines)
                    self.report(f"{name} is declared in more than one file of "
                                f"theories/{sys_name}:{where}")

        first = {}
        for f, body in bodies:
            if not f.startswith("theories/") or body == "":
                continue
            if body not in first:
                first[body] = f
            elif not is_listed(f"identical {first[body]} {f}"):
                self.report(f"{f} is identical to {first[body]} apart from its "
                            "header and imports")

        for key, used in listed.items():
            if not used:
                self.report(f"{EXCEPTIONS} lists '{key}', which is no longer a duplicate")


def declarations(lines):
    """Each declaration's name, qualified by the modules around it
    (sections do not qualify). Lines inside comments that open on a line
    of their own are skipped."""
    stack = []
    in_comment = False
    for line in lines:
        if in_comment:
            in_comment = "*)" not in line
            continue
        if re.match(rf"{SP}*\(\*", line) and "*)" not in line:
            in_comment = True
            continue
        m = re.match(rf"{SP}*Module{SP}+(Type{SP}+)?((Import|Export){SP}+)?[^ \t\n\r\f\v:({{.]+", line)
        if m:
            if ":=" not in line:
                stack.append(m.group(0).split()[-1])
            continue
        if re.match(rf"{SP}*Section{SP}+[^ \t\n\r\f\v.]+", line):
            stack.append(None)
            continue
        if re.match(rf"{SP}*End{SP}+[^ \t\n\r\f\v.]+{SP}*\.", line):
            if stack:
                stack.pop()
            continue
        m = re.match(
            rf"{SP}*(Lemma|Theorem|Corollary|Proposition|Fact|Remark|Definition|Fixpoint"
            rf"|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance"
            rf"|Program{SP}+(Definition|Fixpoint|Lemma)|Equations\??){SP}+[^ \t\n\r\f\v:({{@`.]+",
            line)
        if m:
            name = m.group(0).split()[-1]
            if name != "Derive":
                yield "".join(q + "." for q in stack if q is not None) + name


def run(root, system_imports=SYSTEM_IMPORTS):
    locale.setlocale(locale.LC_ALL, "")
    checker = Checker(root, system_imports)
    vfiles = v_files(root)
    bodies = [(f, checker.check_file(f)) for f in vfiles]
    systems = collated(d for d in os.listdir(checker.path("theories"))
                       if not d.startswith(".")
                       and os.path.isdir(checker.path(os.path.join("theories", d))))
    checker.check_imports(systems)
    checker.check_notices()
    checker.check_ledger(vfiles)
    checker.check_duplicates(systems, bodies)
    checker.check_plans()
    if checker.ok:
        print(f"standards: {len(vfiles)} files checked, no violations")
    return 0 if checker.ok else 1


if __name__ == "__main__":
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    sys.exit(run(sys.argv[1] if len(sys.argv) > 1 else here))
