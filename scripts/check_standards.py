#!/usr/bin/env python3
"""Mechanical checks for docs/standards/. Each rule names the standard it
enforces. Exits non-zero if any rule fails, after reporting them all.

Usage: check_standards.py [ROOT]. ROOT defaults to the repository that
holds this script; scripts/test_checks.py passes the trees of
scripts/check-fixtures/. Standard library only.
"""

import collections
import difflib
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
    "MLTTTarget_Ind": "MLTTTarget LibLogRel",
    "MLTTSigmaId_WeakJ": "LibLogRel",
    "MLTTSigmaId_WeakJ_to_MLTTSigmaId": "MLTTSigmaId_WeakJ MLTTSigmaId LibLogRel",
    "MLTTTarget_to_CartesianTarget": "MLTTTarget CartesianTarget LibRen",
    "MLTTUnivalence_to_MLTTTarget": "MLTTUnivalence MLTTUniverses MLTTTarget LibLogRel",
    "CartesianInterval": "",
    "CartesianInterval_Conj": "CartesianInterval",
    "LibCubical": "LibRen",
    "CartesianPaths": "CartesianInterval LibCubical LibRen",
    "CartesianPaths_SNe": "CartesianPaths CartesianInterval",
    "CartesianPiSigma": "CartesianInterval LibCubical LibRen",
    "CartesianGlue": "CartesianInterval LibCubical LibRen",
    "CartesianGlue_Plain": "CartesianGlue CartesianInterval LibRen",
    "CartesianCircle": "CartesianInterval LibCubical LibRen",
    "CartesianUniverses": "CartesianInterval LibCubical LibRen",
    "CartesianUniverses_SNe": "CartesianUniverses CartesianInterval LibRen",
    "CartesianTarget": "CartesianInterval_Conj CartesianInterval LibCubical LibRen",
    "FeaturePilot_Modules": "CartesianInterval CartesianInterval_Conj LibCubical",
    "FeaturePilot_Classes": "CartesianInterval CartesianInterval_Conj LibCubical",
    "FeaturePilot_Indexed": "CartesianInterval CartesianInterval_Conj LibCubical",
    "LibCert": "",
    "Certificates": "LibCert STLC SystemT STLC_Intrinsic STLC_Scoped STLC_NbE SystemF Linear Graded Fuzz NumFuzz Cost AARA Session LibGrades MLTT MLTTSigmaId MLTTSigmaId_WeakJ MLTTSigmaId_WeakJ_to_MLTTSigmaId MLTTUniverses MLTTUnivalence MLTTUnivalence_to_MLTTTarget MLTTTarget MLTTTarget_to_CartesianTarget CartesianInterval CartesianInterval_Conj CartesianPaths CartesianPaths_SNe CartesianPiSigma CartesianGlue CartesianGlue_Plain CartesianCircle CartesianUniverses CartesianUniverses_SNe CartesianTarget",
}

EXCEPTIONS = "scripts/duplicate-exceptions.txt"
# The exceptions file's lines for cubical pairs outside normalization and
# gluing, frozen on 2026-11-13: such a pair takes no new line (owner
# decision of 2026-11-13, option (d) of docs/plans/cubical-reuse.md).
CUBICAL_FROZEN = "scripts/duplicate-exceptions-cubical.txt"
# Its lines for pairs with no cubical file, frozen the same day: such a
# pair takes a new line only with an owner decision, which adds it to
# both files (owner decision of 2026-11-13, systems-and-layers.md).
OTHER_FROZEN = "scripts/duplicate-exceptions-other.txt"
# Near-copies across the cubical rungs, each with what in its proofs
# changes (systems-and-layers.md, the same decision).
NEAR_COPIES = "scripts/near-copies.txt"
# Top-level lemmas of one system stated twice, kept on purpose, each
# group with its reason (review of section 7 of 2026-11-20, the second
# finding of a lemma restated in C5). The list only shrinks.
STATEMENTS = "scripts/duplicate-statements.txt"
# The cubical rungs, each extending the one before it.
CUBICAL_CHAIN = ["CartesianInterval", "CartesianPaths", "CartesianPiSigma",
                 "CartesianGlue", "CartesianCircle", "CartesianUniverses",
                 "CartesianTarget"]
# A near-copy keeps this share or more of its lines from its partner.
NEAR_COPY = 0.8
# Files of normalization and of the gluing relation, by name.
NORMALIZATION = r"(Nbe|Eval|Gluing)"
# Near-copy pairs over every file under theories/, of any name and
# system (owner decision of 2026-11-16, systems-and-layers.md): the
# pairs present that day, frozen, and the pairs added since, each
# naming the library file it waits on or the boundary it records.
NEAR_PAIRS_FROZEN = "scripts/near-copy-pairs-frozen.txt"
NEAR_PAIRS = "scripts/near-copy-pairs.txt"
# The reasons a listed pair may give.
NEAR_PAIR_REASON = r"(waits on theories/Lib[A-Za-z]+/\S+\.v|boundary: .*\S)"
# Variants built for an experiment, which the map's "Experiments"
# section names; their pairs are exempt. A batch that starts such a
# variant adds its directory here.
EXPERIMENT_VARIANTS = ["CartesianGlue_Plain", "CartesianInterval_Conj",
                       "CartesianPaths_SNe", "CartesianUniverses_SNe",
                       "MLTTSigmaId_WeakJ", "STLC_Intrinsic", "STLC_NbE",
                       "STLC_Scoped"]
# Normalization files of the cubical rungs up to C5, whose pairs stay
# exempt until C5's Norm is done; with them C5's Soundness.v, which
# C5's Norm copied (done 2026-11-19).
NORM_EXEMPT = r"(Nbe|Eval|Gluing|Soundness\.v$)"
# The rungs it covers, fixed: a later rung's normalization takes no
# exemption, even once CUBICAL_CHAIN names it.
NORM_EXEMPT_SYSTEMS = ["CartesianInterval", "CartesianPaths", "CartesianPiSigma",
                       "CartesianGlue", "CartesianCircle", "CartesianUniverses",
                       "CartesianTarget"]
# C5's FaceNormalization.v, which C5's Norm copies from C4's, exempt for
# C5 only (owner decision of 2026-11-19 on C5's Norm and (p4),
# docs/process/decisions.md).
NORM_EXEMPT_C5 = r"FaceNormalization\.v$"

# The whitespace of POSIX [[:space:]], which the shell version matched.
SP = r"[ \t\n\r\f\v]"


LEDGER_ROW = re.compile(r"^\| `([^`]+\.v)` \| ([a-z]+) \| (.*) \|$")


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
        for field in ("Source", "System"):
            if not any(re.search(rf"(^|[ \t\n\r\f\v.]){field}:", h) for h in header):
                self.report(f"{f} header has no '{field}:' field")
        if not any(re.match(rf" *License: ({LICENSE_ALLOWED})", h) for h in header):
            self.report(f"{f} header has no 'License:' line naming one of: "
                        f"{LICENSE_ALLOWED}")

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

        # No axioms or parameters in theories/ (proofs.md), but for a
        # Parameter Inline inside a Module Type under theories/LibCubical/
        # (owner decision of 2026-11-13, route (b) of
        # docs/plans/cubical-reuse.md). A line of an import sentence,
        # such as a wrapped one naming a module Axioms, declares nothing.
        if f.startswith("theories/") and any(
                re.match(r" *(Axiom|Axioms|Parameter|Parameters|Conjecture)( |$)", l)
                and not in_import
                and not (in_type and f.startswith("theories/LibCubical/")
                         and re.match(r" *Parameter Inline\b", l))
                for (l, in_type), in_import
                in zip(module_type_lines(lines), import_lines(lines))):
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

    # Import table (systems-and-layers.md): a directory imports only
    # itself and the directories its row lists. A library (prefix Lib)
    # lists only libraries, and no row lists a translation (infix _to_)
    # but Certificates (decisions.md, 2026-11-17).
    def check_imports(self, systems):
        for sys_name in sorted(self.imports):
            for other in self.imports[sys_name]:
                if "_to_" in other and sys_name != "Certificates":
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
    # docs/sources/ledger/. A row "| `<file>` | <kind> | <follows> |"
    # agrees with its file's header, the source of its provenance
    # (owner, 2026-11-19): the kind is adapted or ported exactly when
    # the header's Source: paragraph says "Adapted from" or "Ported
    # from", and each commit an adapted or ported row names in
    # backquotes is in the header, in full or as a prefix. A written
    # row may name a commit through another file of Loquat.
    def check_ledger(self, vfiles):
        named = set()
        for d, _, files in os.walk(self.path(os.path.join("docs", "sources", "ledger"))):
            for name in collated(files):
                for line in read_lines(os.path.join(d, name))[0]:
                    named.update(re.findall(r"`([^`]+\.v)`", line))
                    row = LEDGER_ROW.match(line)
                    if row:
                        self.check_row(name, *row.groups())
        for f in vfiles:
            parts = f.split(os.sep)
            if parts[0] == "theories" and "/".join(parts[1:]) not in named:
                self.report(f"{f} has no row in docs/sources/ledger/")

    def check_row(self, ledger, rel, kind, follows):
        f = os.path.join("theories", *rel.split("/"))
        if not os.path.isfile(self.path(f)):
            return
        header = []
        for line in read_lines(self.path(f))[0]:
            header.append(line)
            if "*)" in line:
                break
        text = "\n".join(header)
        source = re.search(r"Source:(.*?)(\n[ \t]*\n|\*\))", text, re.S)
        source = " ".join(source.group(1).split()) if source else ""
        said = bool(re.search(r"\b(Adapted|Ported) from", source))
        if kind in ("adapted", "ported") and not said:
            self.report(f"{f}: its row in {ledger} says {kind}, and its "
                        "header's Source: says neither 'Adapted from' "
                        "nor 'Ported from'")
        elif kind == "written" and said:
            self.report(f"{f}: its row in {ledger} says written, and its "
                        "header's Source: says it is adapted or ported")
        found = re.findall(r"\b[0-9a-f]{7,40}\b", text)
        named = re.findall(r"`([0-9a-f]{7,40})`", follows) if kind != "written" else []
        for c in named:
            if not any(h.startswith(c) or c.startswith(h) for h in found):
                self.report(f"{f}: its row in {ledger} names commit {c}, "
                            "which its header does not")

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
        # A group's comment gives in parentheses, before its colon, the
        # number of its lines, which run to the next blank line.
        group = None
        for number, line in enumerate(read_lines(self.path(EXCEPTIONS))[0] + [""], 1):
            if line == "" and group is not None:
                label, start, said, count = group
                if said != count:
                    self.report(f"{EXCEPTIONS}:{start} says the group '{label}' "
                                f"has {said} lines, but it has {count}")
                group = None
            m = re.match(r"# (.*) \((\d+)\):", line)
            if m:
                group = [m.group(1), number, int(m.group(2)), 0]
            if line == "" or line.startswith("#"):
                continue
            if group is not None:
                group[3] += 1
            words = line.split(maxsplit=3)
            kind, a, b = (words + ["", "", ""])[:3]
            key = f"{kind} {a} {b}"
            listed.setdefault(key, False)
            if len(words) < 4:
                self.report(f"{EXCEPTIONS} lists '{key}' with no reason")

        # An identical pair takes no new line (systems-and-layers.md): a
        # cubical pair outside normalization and gluing (option (d)), and
        # a pair with no cubical file. Each kind has its frozen list.
        for frozen_file, covers, what, route in (
                (CUBICAL_FROZEN,
                 lambda a, b: ((is_cubical(a) or is_cubical(b))
                               and not (is_normalization(a) or is_normalization(b))),
                 "a cubical pair outside normalization and gluing",
                 "the file takes route (b) of docs/plans/cubical-reuse.md"),
                (OTHER_FROZEN,
                 lambda a, b: not (is_cubical(a) or is_cubical(b)),
                 "a pair with no cubical file",
                 "the file imports what it shares, or an owner decision "
                 "adds the line to both files")):
            frozen = set()
            if os.path.isfile(self.path(frozen_file)):
                # A line may carry, after its fields, why the file stays
                # copied (owner decision of 2026-11-13, decisions.md, item 3).
                frozen = {" ".join(l.split()[:3])
                          for l in read_lines(self.path(frozen_file))[0]
                          if l and not l.startswith("#")}
            for key in listed:
                kind, a, b = key.split(" ")
                if kind == "identical" and covers(a, b) and key not in frozen:
                    self.report(f"{EXCEPTIONS} lists '{key}', {what} not in "
                                f"{frozen_file}: {route}")
            for key in collated(frozen - set(listed)):
                self.report(f"{frozen_file} lists '{key}', which {EXCEPTIONS} "
                            "no longer lists: delete it")

        def is_listed(key):
            if key in listed:
                listed[key] = True
                return True
            return False

        includes = Includes(self.root)
        for sys_name in systems:
            files = {}
            for d, subdirs, names in os.walk(self.path(os.path.join("theories", sys_name))):
                for n in names:
                    if n.endswith(".v"):
                        f = os.path.relpath(os.path.join(d, n), self.root)
                        for name in declarations(read_lines(self.path(f))[0]):
                            files.setdefault(name, set()).add(f)
                        for name in includes.brought(f, sys_name, self.report):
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

    # Near-copies across the cubical rungs (systems-and-layers.md): a
    # file that keeps NEAR_COPY or more of its lines from the same-named
    # file of a lower rung, as difflib matches whole lines, and is not
    # identical to it apart from header and imports, which the
    # duplicate check covers. A warning, unless NEAR_COPIES lists it.
    def check_statements(self, systems):
        """Two top-level lemmas of one system with the same statement
        after their binders fail, unless a line of STATEMENTS names the
        group, its members `<file>:<name>` in sorted order, then why."""
        listed = {}
        if os.path.isfile(self.path(STATEMENTS)):
            for line in read_lines(self.path(STATEMENTS))[0]:
                if not line or line.startswith("#"):
                    continue
                words = line.split()
                members = [w for w in words if re.match(r"theories/\S+\.v:\S+$", w)]
                key = " ".join(members)
                listed[key] = False
                if len(words) == len(members):
                    self.report(f"{STATEMENTS} lists '{key}' with no reason")
        for sys_name in systems:
            groups = {}
            for d, subdirs, names in sorted(os.walk(self.path(os.path.join("theories", sys_name)))):
                for n in sorted(names):
                    if n.endswith(".v"):
                        f = os.path.relpath(os.path.join(d, n), self.root)
                        for name, text in top_statements(read_lines(self.path(f))[0]):
                            groups.setdefault(text, []).append(f"{f}:{name}")
            for text in sorted(groups):
                if len(groups[text]) < 2:
                    continue
                key = " ".join(collated(groups[text]))
                if key in listed:
                    listed[key] = True
                else:
                    self.report(f"{key} state the same lemma; use the first, "
                                f"or give the reason in {STATEMENTS}")
        for key, used in listed.items():
            if not used:
                self.report(f"{STATEMENTS} lists '{key}', which no longer states one lemma twice")

    def check_near_copies(self, bodies):
        listed = {}
        if os.path.isfile(self.path(NEAR_COPIES)):
            for line in read_lines(self.path(NEAR_COPIES))[0]:
                if line == "" or line.startswith("#"):
                    continue
                words = line.split(maxsplit=2)
                key = " ".join(words[:2])
                listed[key] = False
                if len(words) < 3:
                    self.report(f"{NEAR_COPIES} lists '{key}' with no reason")
        body = dict(bodies)
        for i, rung in enumerate(CUBICAL_CHAIN):
            top = f"theories/{rung}/"
            for f in (f for f, _ in bodies if f.startswith(top)):
                rel = f[len(top):]
                below = [g for g in (f"theories/{r}/{rel}" for r in CUBICAL_CHAIN[:i])
                         if g in body]
                if any(body[g] == body[f] for g in below):
                    continue
                new = read_lines(self.path(f))[0]
                best = (0.0, "")
                for g in below:
                    match = difflib.SequenceMatcher(
                        None, read_lines(self.path(g))[0], new, autojunk=False)
                    same = sum(m.size for m in match.get_matching_blocks())
                    best = max(best, (same / max(len(new), 1), g))
                if best[0] < NEAR_COPY:
                    continue
                key = f"near {f}"
                if key in listed:
                    listed[key] = True
                else:
                    self.warn(f"{f} is a near-copy of {best[1]} ({int(best[0] * 100)}% "
                              "of its lines unchanged): its batch says what in its "
                              f"proofs changes, and {NEAR_COPIES} lists it")
        for key, used in listed.items():
            if not used:
                self.report(f"{NEAR_COPIES} lists '{key}', which is no longer a near-copy")


    # Near-copy pairs over every file under theories/ (owner decision of
    # 2026-11-16, systems-and-layers.md): two files, not identical apart
    # from header and imports, one of which keeps NEAR_COPY or more of the
    # lines of its body in the other's, as difflib matches whole lines; a
    # body is what check_file returns, the file without its header, its
    # imports and its blank lines, which any two files share. Such a pair
    # fails unless NEAR_PAIRS_FROZEN holds it or NEAR_PAIRS lists it with
    # a reason of the form NEAR_PAIR_REASON, or it is exempt. Lines whose
    # text is in more than COMMON files are left out of the index that
    # picks the candidates, and counted as matching, so no pair is missed
    # that shares a line of the index.
    def check_near_pairs(self, bodies):
        COMMON = 40
        frozen = {}
        if os.path.isfile(self.path(NEAR_PAIRS_FROZEN)):
            for line in read_lines(self.path(NEAR_PAIRS_FROZEN))[0]:
                if line and not line.startswith("#"):
                    frozen[" ".join(line.split()[:3])] = False
        listed = {}
        if os.path.isfile(self.path(NEAR_PAIRS)):
            for line in read_lines(self.path(NEAR_PAIRS))[0]:
                if line == "" or line.startswith("#"):
                    continue
                words = line.split(maxsplit=3)
                key = " ".join(words[:3])
                listed[key] = False
                if len(words) < 4 or not re.match(NEAR_PAIR_REASON, words[3]):
                    self.report(f"{NEAR_PAIRS} lists '{key}' with no reason naming "
                                "the library file it waits on or a boundary")
        body = dict(bodies)
        files = [f for f, b in bodies if f.startswith("theories/") and b != ""]
        lines = {f: body[f].splitlines() for f in files}
        counts = {f: collections.Counter(lines[f]) for f in files}
        df = collections.Counter()
        for f in files:
            df.update(counts[f].keys())
        index = collections.defaultdict(list)
        for f in files:
            for x in counts[f]:
                if df[x] <= COMMON:
                    index[x].append(f)
        seen = set()
        for f in files:
            common = sum(c for x, c in counts[f].items() if df[x] > COMMON)
            shared = collections.Counter()
            for x, c in counts[f].items():
                if df[x] <= COMMON:
                    for g in index[x]:
                        if g != f:
                            shared[g] += min(c, counts[g][x])
            for g, n in shared.items():
                key = " ".join(["pair"] + collated([f, g]))
                if (n + common < NEAR_COPY * len(lines[f]) or key in seen
                        or body[f] == body[g] or near_pair_exempt(f, g)):
                    continue
                seen.add(key)
                a, b = key.split(" ")[1:]
                match = difflib.SequenceMatcher(None, lines[a], lines[b], autojunk=False)
                same = sum(m.size for m in match.get_matching_blocks())
                share = max(same / max(len(lines[a]), 1), same / max(len(lines[b]), 1))
                if share < NEAR_COPY:
                    continue
                if key in frozen:
                    frozen[key] = True
                elif key in listed:
                    listed[key] = True
                else:
                    self.report(f"{a} and {b} are near-copies ({int(share * 100)}% of "
                                "one's lines kept in the other): no new file starts "
                                f"from a copy; {NEAR_PAIRS} lists the pair only with the "
                                "library file it waits on or the boundary it records")
        for kind, table in ((NEAR_PAIRS_FROZEN, frozen), (NEAR_PAIRS, listed)):
            for key, used in table.items():
                if not used:
                    self.report(f"{kind} lists '{key}', which is no longer a near-copy "
                                "pair: delete it")


def near_pair_exempt(f, g):
    """A pair with a file of a variant built for an experiment, or of
    the cubical rungs' normalization up to C5's Norm, or C5's
    FaceNormalization.v."""
    sa, sb = f.split("/")[1], g.split("/")[1]
    if sa in EXPERIMENT_VARIANTS or sb in EXPERIMENT_VARIANTS:
        return True
    if sa in NORM_EXEMPT_SYSTEMS and sb in NORM_EXEMPT_SYSTEMS and any(
            h.split("/")[1] == "CartesianTarget"
            and re.match(NORM_EXEMPT_C5, os.path.basename(h)) for h in (f, g)):
        return True
    return (sa in NORM_EXEMPT_SYSTEMS and sb in NORM_EXEMPT_SYSTEMS
            and any(re.match(NORM_EXEMPT, os.path.basename(h)) for h in (f, g)))


def is_cubical(f):
    parts = f.split("/")
    return len(parts) > 2 and (parts[1].startswith("Cartesian") or parts[1] == "LibCubical")


def is_normalization(f):
    return re.match(NORMALIZATION, os.path.basename(f)) is not None


def import_lines(lines):
    """For each line, whether it lies in an import sentence, which may
    run over several lines through the period that ends it."""
    in_import = False
    for line in lines:
        if in_import or re.match(rf"(From|Require|Import|Export){SP}", line):
            in_import = not re.search(rf"\.({SP}|$)", line)
            yield True
        else:
            yield False


def module_type_lines(lines):
    """Each line, with whether it lies inside a Module Type."""
    stack = []
    for line in lines:
        yield line, "type" in stack
        m = re.match(rf"{SP}*Module{SP}+(Type{SP}+)?", line)
        if m and ":=" not in line:
            stack.append("type" if m.group(1) else "module")
        elif re.match(rf"{SP}*Section{SP}+", line):
            stack.append("section")
        elif re.match(rf"{SP}*End{SP}+[^ \t\n\r\f\v.]+{SP}*\.", line) and stack:
            stack.pop()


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


def statement_end(text):
    """The index of the colon after a statement's binders: the first one
    outside brackets that is not part of `:=` or `::`, or -1."""
    depth = 0
    for i, c in enumerate(text):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif (c == ":" and depth == 0 and text[i + 1:i + 2] not in ("=", ":")
              and text[i - 1:i] != ":"):
            return i
    return -1


def top_statements(lines):
    """Each top-level lemma's name and statement after its binders,
    whitespace collapsed: Lemma, Theorem and Corollary outside every
    section and module, up to its `Proof`. Lines inside comments that
    open on a line of their own are skipped, as by `declarations`."""
    depth = 0
    in_comment = False
    current = None
    for line in lines + ["Proof."]:
        if in_comment:
            in_comment = "*)" not in line
            continue
        if current is not None:
            m = re.search(r"(^|\s)Proof\b", line)
            if m is None:
                current[1].append(line)
                continue
            current[1].append(line[:m.start()])
            name, parts = current
            current = None
            text = re.sub(r"\(\*.*?\*\)", " ", " ".join(parts), flags=re.S)
            text = " ".join(text.split()).rstrip(".").rstrip()
            colon = statement_end(text)
            if colon >= 0 and text[colon + 1:].strip():
                yield name, text[colon + 1:].strip()
        if re.match(rf"{SP}*\(\*", line) and "*)" not in line:
            in_comment = True
            continue
        if re.match(rf"{SP}*(Module|Section){SP}+", line) and ":=" not in line:
            depth += 1
            continue
        if re.match(rf"{SP}*End{SP}+[^ \t\n\r\f\v.]+{SP}*\.", line):
            depth = max(0, depth - 1)
            continue
        m = re.match(r"(Lemma|Theorem|Corollary)\s+([^ \t:({@`.]+)(.*)", line)
        if m and depth == 0:
            current = (m.group(2), [m.group(3)])
            if re.search(r"(^|\s)Proof\b", m.group(3)):
                current = None


# The names a file brings by `Include` of a module outside its own
# directory, such as a route (b) file's `Include` of a LibCubical functor
# (backlog line of 2026-11-13): each declaration of the included module,
# and of the modules it includes in turn, qualified by the modules around
# the `Include`. An `Include` inside a Module Type brings only an
# interface, and one of a module of the file's own directory brings
# names that its own file already declares; neither is read.
REQUIRE = re.compile(
    rf"(?:From{SP}+Loquat\.([\w']+){SP}+)?Require{SP}+(?:(?:Import|Export){SP}+)?"
    rf"((?:[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*{SP}*)+)\.(?![\w'])")


class Includes:
    def __init__(self, root):
        self.root = root
        self.files = {}

    def structure(self, rel):
        """Each module of a file, by its path in the file: its declarations,
        relative to it, and its Includes, each with whether a Module Type
        holds it; and the Loquat files the file requires."""
        if rel in self.files:
            return self.files[rel]
        lines = read_lines(os.path.join(self.root, rel))[0]
        mods = {(): ([], [])}
        stack = []
        in_comment = False
        pending = None
        for line in lines:
            if in_comment:
                in_comment = "*)" not in line
                continue
            if pending is None and re.match(rf"{SP}*\(\*", line) and "*)" not in line:
                in_comment = True
                continue
            here = tuple(n for n, _ in stack if n is not None)
            in_type = any(t for _, t in stack)
            m = re.match(rf"{SP}*Include{SP}+(.*)", line)
            if pending is not None or m:
                pending = (pending or (here, in_type, ""))
                pending = (pending[0], pending[1],
                           pending[2] + " " + (m.group(1) if m and not pending[2] else line))
                if re.search(rf"\.{SP}*$", line):
                    mods[pending[0]][1].append((pending[2].split()[0].split("(")[0].rstrip("."),
                                                pending[1]))
                    pending = None
                continue
            m = re.match(rf"{SP}*Module{SP}+(Type{SP}+)?((Import|Export){SP}+)?"
                         rf"[^ \t\n\r\f\v:({{.]+", line)
            if m:
                if ":=" not in line:
                    stack.append((m.group(0).split()[-1], bool(m.group(1))))
                    mods.setdefault(tuple(n for n, _ in stack if n is not None), ([], []))
                continue
            if re.match(rf"{SP}*Section{SP}+[^ \t\n\r\f\v.]+", line):
                stack.append((None, False))
                continue
            if re.match(rf"{SP}*End{SP}+[^ \t\n\r\f\v.]+{SP}*\.", line):
                if stack:
                    stack.pop()
                continue
            mods[here][0].extend(declarations([line]))
        required = []
        for m in REQUIRE.finditer("\n".join(lines)):
            for name in m.group(2).split():
                path = (["Loquat", m.group(1)] if m.group(1) else []) + name.split(".")
                if path[0] == "Loquat":
                    f = os.path.join("theories", *path[1:]) + ".v"
                    if os.path.isfile(os.path.join(self.root, f)):
                        required.append(f)
        self.files[rel] = (mods, required)
        return self.files[rel]

    def resolve(self, head, rel, at):
        """The file and module path that an Include's module names: a
        Loquat path, a module around it or before it in its file, or a
        module at the top of a file it requires, directly or not."""
        parts = head.split(".")
        if parts[0] == "Loquat":
            for k in range(len(parts), 2, -1):
                f = os.path.join("theories", *parts[1:k]) + ".v"
                if os.path.isfile(os.path.join(self.root, f)):
                    return f, tuple(parts[k:])
            return None
        mods = self.structure(rel)[0]
        for k in range(len(at), -1, -1):
            if at[:k] + tuple(parts) in mods:
                return rel, at[:k] + tuple(parts)
        seen, todo = {rel}, list(self.structure(rel)[1])
        while todo:
            f = todo.pop(0)
            if f in seen:
                continue
            seen.add(f)
            if tuple(parts) in self.structure(f)[0]:
                return f, tuple(parts)
            todo.extend(self.structure(f)[1])
        return None

    def names(self, rel, mod, report, seen=()):
        decls, incs = self.structure(rel)[0].get(mod, ([], []))
        out = list(decls)
        for head, _ in incs:
            target = self.resolve(head, rel, mod)
            if target is None:
                report(f"{rel} includes {head}, a module the duplicate check cannot find")
            elif target not in seen:
                out += self.names(*target, report, seen + ((rel, mod),))
        return out

    def brought(self, rel, sys_name, report):
        own = os.path.join("theories", sys_name) + os.sep
        for mod, (_, incs) in self.structure(rel)[0].items():
            for head, in_type in incs:
                if in_type:
                    continue
                target = self.resolve(head, rel, mod)
                if target is None:
                    report(f"{rel} includes {head}, a module the duplicate check cannot find")
                elif not target[0].startswith(own):
                    for name in self.names(*target, report):
                        yield "".join(q + "." for q in mod) + name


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
    checker.check_statements(systems)
    checker.check_near_copies(bodies)
    checker.check_near_pairs(bodies)
    checker.check_plans()
    if checker.ok:
        print(f"standards: {len(vfiles)} files checked, no violations")
    return 0 if checker.ok else 1


if __name__ == "__main__":
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    sys.exit(run(sys.argv[1] if len(sys.argv) > 1 else here))
