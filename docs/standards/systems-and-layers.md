# Systems and layers

How directories relate, what a system may import, and what may be
copied. [directories.md](directories.md) says what each directory
holds.

**Three kinds of directory.** Each directory under `theories/` is a
system, a library or a translation, and has a row in the import table
below. A system has its own row in the system map and owns its
statements: its syntax, its judgments and its headline theorems. A
library holds code that several systems share, and has no row in the
map. A translation relates two systems, for instance by mapping one
into the other to prove a property of the first from the second.

## Sharing

**Systems may share code; they need not.** A system imports the Rocq
standard library, Equations, its own files, and the libraries and
systems its row lists. A system whose row lists nothing restates
everything it uses, and that stays a legitimate choice where binders
or techniques are what an experiment compares. Restating everything
keeps a change to one system from breaking another, but the dependent
ladder showed its cost: `MLTT`, `MLTTSigmaId` and `MLTTSigmaId_WeakJ`
began as near-copies of about 75,000 lines together. A system that
shares code does so in one of two ways.

- **Through a library.** Shared material, such as substitution
  infrastructure, the generic typing interface, or lemmas about
  conversion that hold for every system using them, lives in a library
  directory named with the prefix `Lib`. A library imports only the
  pinned dependencies and other libraries, never a system. This is the
  preferred way: systems stay peers, the shared code has one owner, and
  no web of dependencies grows between systems.
- **By extension.** A system may import another whole when the table
  declares it an extension of that system, as D4 extends D3: its terms
  and judgments are the earlier system's, and it adds assumptions or
  results. Here a library would split one system in two for nothing.

A shared import respects these rules. They keep what independence
protected: a shared file's statements hold unchanged in each system
that imports it, and each system's audit still covers everything its
theorems use.

1. **Statements hold unchanged.** A system imports a file only if every
   statement in it holds, unchanged, of the importing system. A file
   about terms can be shared only between systems with the same terms;
   when the terms differ, the file is restated, or the shared part is
   made generic over what differs.
2. **Imported files are not patched.** An importing system takes a file
   as it is. A change to a shared file is a change to every system that
   imports it, and `make verify` checks them all.
3. **The audit stays per system.** Each system's headline theorems are
   listed in its audit file, and `Print Assumptions` on them covers the
   shared lemmas they use. A library has no headline theorems of its
   own.
4. **Independence is recorded.** Whether a system shares code, and
   what it shares, is recorded in its row below and in the headers of
   its files.

**Translations.** A translation directory is named
`<Source>_to_<Target>` after the two systems it relates, and imports
both, with the libraries and systems they import. Nothing else imports
a translation but `Certificates`, which imports one whose theorem
fills a cell it certifies, as D2-W's Cons. Its results fill cells of
the source system in the map, and its headline theorems are listed in
the audit file of the source system's section. Its file headers name
the directory in `System:`.

**Variants are systems.** A second version of a system, proved with a
different technique, is its own directory named after the original with
a suffix for the technique (`STLC_LN` for locally nameless, `STLC_NbE`
for normalization by evaluation), with its own row below and in the
system map.

## Features

Loquat favours library-based reuse over copying, and builds a
collection of features that systems compose, not a strict ladder of
rungs. Build as if there will be more systems than the ones planned.

**A system is features plus an assembly** (owner, 2026-11-16). A
system's directory holds its assembly: its closed syntax, judgments and relations; the
instances, or rows, of each feature's interface; and the proofs that
dispatch to shared cases. A statement that holds for another system
belongs in a library. A batch that adds a system reports the size of
its assembly, in lines.

**Extract at the second user, written as a feature from the first**
(owner, 2026-11-16). A feature moves into a library when a second system needs it with the
same statements; before that, a library would generalize from one
case. Until then its files stay in their system, written so that they
name no other feature's constructors. A file that needs two features'
constructors is an interaction module, named for both
([`../vision.md`](../vision.md), "Extension and variation").

**The simple systems and the two families stay apart** (owner,
2026-11-16). No batch unifies the binding code of the simple systems
(sections 1 to 5 of the map), or a dependent feature with its cubical
namesake (Π of section 6 with Π of section 7, say): they differ in
binders, judgments and proof technique, so a statement general enough
for both would say less of each. Extraction at the second user, above,
applies within the simple systems and within each family.

**A library lemma takes only the hypotheses its proof uses** (owner,
2026-11-16). State
hypotheses in groups (the basic ones; the substitution theorem), so
that a lemma does not require a group it never reads; `Default Proof
Using "All"` makes every lemma of a section require them all. Where a
group recurs across a system's files, declare it once in the library
as a property class, like `LibLogRel`'s `TypingBaseProperties`, with
one instance per system. New files of `LibLogRel` do this, and old
ones are converted when a batch touches them; this is that library's
convention, and the one adopted below. A system restates only the
statements an audit file lists; other callers use the library's lemma,
and a wrapper file that holds only one-line proofs is deleted with its
line in `scripts/duplicate-exceptions.txt`.

**Classes for new library code** (owner, 2026-11-20, at part (p5) of
[`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), on the
evidence of its feature pilot, `../experiments/feature-pilot.md`). The
libraries share code by two mechanisms: sections and classes, as
`LibLogRel` does, and module types with functors, as route (b) of that
plan does in `LibCubical`. In the owner's words: "Version (i),
classes, is the convention for new library code, in `LibLogRel`,
`LibCubical` and any later library." With it the owner adopted two
rules: "an interface states each type former's fields once, in that
former's own class", and "existing `LibCubical` module types, and
those in `LibLogRel`, are converted only when a batch touches them for
another reason". No other existing file is converted for uniformity,
unless the owner decides a conversion on a stated cost: the cubical
rungs' normalization and gluing copies, C2 to C5, are such a case,
converted through the plan's part (p6). A plan proposes a different
convention only when a build fails or cannot complete under the
adopted one, or when the same statements built both ways differ by
more than a quarter in hand-written non-blank lines.

## No copies

**A variant does not copy a sibling, and no new system or feature
starts from a copy** (owner, 2026-11-16). A new system, variant, rung or feature imports
or extends the library, or the system it extends, for what holds of
it unchanged, and restates only what its own terms or
technique change. A file that comes out identical to another is
shared, or decided by the owner. Copies cost three times: the ladder's
copies of LogRel-Coq took about 83 commits to make and then to move
into `LibLogRel`; a fix is made once per copy; and what a system adds
is hidden among what it repeats.

`scripts/check_standards.py` enforces the rule with the checks below.
Each has list files under `scripts/` for the copies that were present
when the check began. A line that no longer names a copy fails, so the
lists only shrink, except as the last paragraph of this section
allows.

- **Duplicate names.** A declaration name defined in two files of one
  directory fails, counting the names a file brings by `Include` of a
  module outside its directory, such as a route (b) file's LibCubical
  functor, unless a `name` line of `duplicate-exceptions.txt`
  gives the reason: the name is kept as an adapted source has it, or
  names two notions. `name` lines are not frozen, and a line with no
  reason fails.
- **Duplicate statements.** Two lemmas of one directory, outside every
  section and module, whose statements after their binders are the
  same text fail, unless a line of `duplicate-statements.txt` names
  the group with its reason, such as two proofs of one headline
  theorem that an experiment compares. The list only shrinks. A
  lemma stated under a row's aliases is the same lemma: the existing
  one rewrites there too (review of section 7 of 2026-11-20, the
  second finding of a lemma restated in C5).
- **Identical files.** Two files under `theories/` that are identical
  apart from their headers and imports fail, unless an `identical`
  line of `duplicate-exceptions.txt` holds the pair. A file with
  nothing after its imports only re-exports, and is no copy. The lines
  are grouped by pair of systems and subdirectory, each group saying
  how the terms differ and each file naming the modules of its own
  rung it imports (owner, 2026-10-20). Two frozen lists limit the
  lines:
  `duplicate-exceptions-cubical.txt` for pairs of cubical files
  outside normalization and gluing, and `duplicate-exceptions-other.txt`
  for pairs with no cubical file. The check fails on a line that its
  frozen list does not hold, and on a frozen line the exceptions file
  no longer has.
- **Near-copy pairs.** Two files under `theories/`, of any system and
  any name, are a near-copy pair when one keeps 80% or more of the
  lines of its body (the file without its header, imports and blank
  lines) in the other's (owner, 2026-11-16). The pair fails unless
  `near-copy-pairs-frozen.txt` holds it, or `near-copy-pairs.txt`
  lists it with one of two reasons that the batch's plan also gives:
  the library file the copy waits on (`waits on theories/Lib…/….v`),
  or a boundary (`boundary: …`), which needs a library attempt of at
  most two batches and that attempt's result.
- **Near-copies in the cubical chain.** A file that shares its name
  with a file of another rung of its extension chain, with 80% or more
  of its lines unchanged from it, is listed in `near-copies.txt` with
  what in its proofs changes. The script warns on one not listed and
  fails on a listed file that is no longer one. This list is for the
  near-copies it already holds: a new one follows the rule for
  near-copy pairs.

Two kinds of pair are exempt from the near-copy pairs check. The first
is a pair with a file of a variant built for an experiment: the
directories the script's `EXPERIMENT_VARIANTS` names, each named by
the map's "Experiments" section. A batch that starts such a variant
adds its directory; a translation is no variant. The second is the
normalization of the cubical rungs C1a to C5, which went in by copy
before this rule: their `Nbe*`, `Eval*` and `Gluing*` files and C5's
`Soundness.v` and `FaceNormalization.v`, fixed by name in the script.
Nothing begun after C5's Norm takes that exemption, and no new
exception line is added for a normalization or gluing pair.

What a batch may add to the lists:

- A `waits on` or `boundary:` line for a new near-copy pair, as above.
- For a cubical file outside normalization and gluing, nothing:
  importing its own rung's modules is no reason for a copy. A file
  identical across rungs takes route (b) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), and a file
  that differs says in its plan what in its proofs changes.
- An `identical` line for a pair with no cubical file, with the same
  line in `duplicate-exceptions-other.txt`, only in a batch that cites
  an owner decision for that pair (owner, 2026-11-13). The script cannot check the
  decision, so the review checklist asks for it.
- A rename of both files of a pair in `duplicate-exceptions-other.txt`,
  with that pair's line edited in place in both lists, needs no new
  decision when three conditions hold: git shows each file as a rename
  (`git show -M --name-status`, status `R`); every line added to the
  frozen list replaces a removed line for those two files; and the
  commit message names the old and new paths. A batch renames only
  when it has its own reason to touch both files; no batch runs only
  to rename (owner, 2026-11-19).

## Layers

**Layers are descriptive.** The stages in [`../vision.md`](../vision.md)
(specification, syntactic metatheory, semantic metatheory, algorithms)
help a reader find where a proof sits; a system may organize its files
differently. A file header names its stage in the optional `Layer:`
field ([file-layout.md](file-layout.md)). A translation that maps one
system's judgments into another's is a model of the first, so those
files sit in semantic metatheory; the translation of terms itself is
`syntax`.

## Import table

`scripts/check_standards.py` holds its own copy of this table, in
`SYSTEM_IMPORTS`, and fails on a directory with no row there. Change the
two together.

| Directory | May also import |
| --- | --- |
| `STLC` | `LibSteps`, `LibRen` |
| `SystemT` | `LibSteps`, `LibRen` |
| `STLC_Intrinsic` | `LibSteps` |
| `STLC_Scoped` | `LibSteps` |
| `STLC_NbE` | `STLC`, as an extension |
| `SystemF` | `LibSteps`, `LibRen` |
| `Linear` | `LibRen` |
| `Graded` | `LibSteps`, `LibGrades`, `LibRen` |
| `Fuzz` | `LibSteps`, `LibGrades`, `LibRen` |
| `NumFuzz` | `Fuzz` (its sensitivities), `LibSteps`, `LibGrades`, `LibRen` |
| `Cost` | `LibSteps`, `LibRen` |
| `AARA` | `LibRen` |
| `Session` | `LibSteps`, `LibRen` |
| `LibSteps` | nothing |
| `LibGrades` | nothing |
| `LibRen` | nothing |
| `LibLogRel` | nothing |
| `MLTT` | `LibLogRel` |
| `MLTTSigmaId` | `LibLogRel` |
| `MLTTUniverses` | `LibLogRel` |
| `MLTTUnivalence` | `MLTTUniverses`, `LibLogRel` |
| `MLTTTarget` | `LibLogRel` |
| `MLTTTarget_Ind` | `MLTTTarget` (its feature `Families/`, the schema of inductive families), `LibLogRel` |
| `MLTTSigmaId_WeakJ` | `LibLogRel` |
| `MLTTSigmaId_WeakJ_to_MLTTSigmaId` | `MLTTSigmaId_WeakJ`, `MLTTSigmaId` and `LibLogRel`, as a translation |
| `MLTTTarget_to_CartesianTarget` | `MLTTTarget` and `CartesianTarget`, as a translation, and `LibRen` (C5's renamings) |
| `MLTTUnivalence_to_MLTTTarget` | `MLTTUnivalence` and `MLTTUniverses` (D4 and the D3 judgments it is over) and `MLTTTarget`, as a translation, and `LibLogRel` (the formers D4's axioms are stated over) |
| `CartesianInterval` | nothing |
| `CartesianInterval_Conj` | `CartesianInterval` (its dimension terms and their laws) |
| `LibCubical` | `LibRen` |
| `CartesianPaths` | `CartesianInterval`, as an extension, `LibCubical` and `LibRen` |
| `CartesianPaths_SNe` | `CartesianPaths` (its syntax and syntax laws) and `CartesianInterval` |
| `CartesianPiSigma` | `CartesianInterval`, as an extension, `LibCubical` and `LibRen` |
| `CartesianGlue` | `CartesianInterval`, as an extension, `LibCubical` and `LibRen` |
| `CartesianGlue_Plain` | `CartesianGlue` (its syntax and syntax laws, and its normalization function for a comparison), `CartesianInterval`, and `LibRen`, whose lifting of renamings C2's syntax uses |
| `CartesianCircle` | `CartesianInterval`, as an extension, `LibCubical` and `LibRen` |
| `CartesianUniverses` | `CartesianInterval`, as an extension, `LibCubical` and `LibRen` |
| `CartesianUniverses_SNe` | `CartesianUniverses` (its syntax and syntax laws), `CartesianInterval` and `LibRen` |
| `CartesianTarget` | `CartesianInterval_Conj`, as an extension, `CartesianInterval` (its dimension terms and their laws), `LibCubical` and `LibRen` |
| `FeaturePilot_Modules` | `CartesianInterval` and `CartesianInterval_Conj` (the rows of the interval) and `LibCubical` (the pilot's features) |
| `FeaturePilot_Classes` | `CartesianInterval` and `CartesianInterval_Conj` (the instances of the interval) and `LibCubical` (the pilot's features) |
| `FeaturePilot_Indexed` | `CartesianInterval` and `CartesianInterval_Conj` (the interval at each) and `LibCubical` (the pilot's indexed syntax) |
| `LibCert` | nothing |
| `Certificates` | `LibCert`, `LibGrades`, and the systems whose certificates it gives: STLC to Session, D1 to D5 with D2-W and its translation into D2 (`MLTTSigmaId_WeakJ_to_MLTTSigmaId`), D4's embedding into D5 (`MLTTUnivalence_to_MLTTTarget`) and D5's translation into C5 (`MLTTTarget_to_CartesianTarget`), C1a to C1c with C1a-Conj and C1b-SNe, C2, C2-Plain, C3, C4, C4-SNe and C5 |
