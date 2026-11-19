# Systems and layers

**Three kinds of directory.** Each directory under `theories/` is a
system, a library or a translation, and has a row in the import table
below. A system has its own row in the system map and owns its
statements: its syntax, its judgments and its headline theorems. A
library holds code that several systems share, and has no row in the
map. A translation relates two systems, for instance by mapping one
into the other to prove a property of the first from the second.

**Systems may share code; they need not.** A system imports the Rocq
standard library, Equations, its own files, and the libraries and
systems its row lists. Independence stays a legitimate choice: a system
whose row lists nothing restates everything it uses, as most do today.
A system that shares code does so in one of two ways.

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

A shared import respects these rules.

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
a translation, but `Certificates`, which imports one whose theorem
fills a cell it certifies, as D2-W's Cons (decisions.md, 2026-11-17). Its results fill cells of the source system in the map,
and its headline theorems are listed in the audit file of the source
system's section. Its file headers name the directory in `System:`.

**Variants are systems.** A second version of a system, proved with a
different technique, is its own directory named after the original with
a suffix for the technique (`STLC_LN` for locally nameless, `STLC_NbE`
for normalization by evaluation), with its own row below and in the
system map.

**A variant does not copy a sibling.** A new variant, or a new rung,
imports or extends the library, or the system it extends, for what
holds of it unchanged, and never copies a sibling's file; it restates
only what its own terms or technique change (owner request of
2026-10-20, after the ladder's copies of LogRel-Coq took about 83
commits to make and then move into `LibLogRel`).
`scripts/check_standards.py` fails when a declaration name is defined
in two files of one directory, or when two files under `theories/` are
identical apart from their headers and imports (a file with nothing
after its imports only re-exports, and is no copy). Intended
exceptions are listed, each with its reason, in
`scripts/duplicate-exceptions.txt`; on 2026-10-20 they were ten names
kept as LogRel-Coq has them or naming two notions, and 182 files of D1
to D5 and D2-W restated over different terms, which the deduplication
in the backlog removes. A copied file is exempt only with a reason it
cannot import its sibling: the files restated over different terms
are grouped by pair of systems and subdirectory, each group with a
line saying how the terms differ and each file with the modules of its
own rung it imports (owner request of 2026-10-20). A listed exception
with no reason, or one that no longer occurs, fails the check, so the
list only shrinks unless a batch adds a line with its reason; since
2026-11-13 the two freezes below limit which lines a batch may add.
Since 2026-11-13 (owner decision, option (d) of
[`../plans/cubical-reuse.md`](../plans/cubical-reuse.md)), importing its
own rung's modules is no reason for a new copy of a cubical file
outside normalization and gluing (the `Nbe*`, `Eval*` and `Gluing*`
files, which stay allowed up to C5's Norm and no further, as the
paragraph "No new system or feature starts from a copy" below says): a
file identical across rungs takes route (b) of that plan, and a new
copy states what in its proofs changes. Lines already in the
exceptions file stay until their files are converted. A file that
shares its name with a file of another rung of its extension chain,
with 80% or more of its lines unchanged from it, is a near-copy;
the batch that adds it says in its plan what in its proofs changes,
and lists it with that in `scripts/near-copies.txt`. That warning path
holds only for the near-copies it already lists: a new cubical
near-copy outside C5's Norm follows the no-copy rule below, naming the
library file it waits on (`waits on`) or recording a boundary
(`boundary:`). `scripts/check_standards.py` warns on a near-copy not listed there,
and fails on a listed file that is no longer one; the near-copies
present when the check began, on 2026-11-13, are listed as such. It
also fails on an exceptions line for a cubical pair outside
normalization and gluing that `scripts/duplicate-exceptions-cubical.txt`
does not hold: that file froze those lines on 2026-11-13, and only
shrinks, as route (b) takes their files in.
An `identical` line for a pair with no cubical file is added only with
an owner decision (owner decision of 2026-11-13,
[`../process/decisions.md`](../process/decisions.md)): the check fails
on such a line that `scripts/duplicate-exceptions-other.txt` does not
hold, and on a line there that the exceptions file no longer has. That
file froze the 209 such lines of 2026-11-13, all of D1 to D5 and D2-W;
it shrinks as the backlog's deduplication takes their files in, and
gains a line, with the exceptions file, only in a batch that cites the
owner's decision for it. One standing decision covers renames (owner
decision of 2026-11-19): a batch with its own reason to touch both
files of a pair there may rename them, and edit that pair's line in
place in both lists, when git shows each file as a rename
(`git show -M --name-status`, status `R`), every line added to the
frozen list replaces a removed line for those two files, and the
commit message names the old and new paths; no batch runs only to
rename. This holds for a variant as for a rung: a
variant restates what its technique changes, and a file that comes out
identical is shared or decided by the owner. Lines for cubical
normalization and gluing pairs are in neither frozen list up to C5's
Norm; after it, no such pair is added, and `name` lines are not
frozen.

**No new system or feature starts from a copy** (owner decision of
2026-11-16, [`../process/decisions.md`](../process/decisions.md), which
favours library-based reuse over copying). Two files under `theories/`,
of any system and any name, not identical apart from header and
imports, are a near-copy pair when one keeps 80% or more of the lines
of its body (the file without its header, imports and blank lines) in
the other's. `scripts/check_standards.py` fails on such a pair unless
`scripts/near-copy-pairs-frozen.txt`, which froze the 642 pairs of
2026-11-16 and only shrinks, holds it, or the plan of the batch that
adds it does one of two things, and `scripts/near-copy-pairs.txt` lists
the pair with it: names the library file the copy waits on
(`waits on theories/Lib…/….v`), or records a boundary (`boundary: …`),
which needs a library attempt of at most two batches and that
attempt's result. A line in either file that no longer names a pair
fails too. Two kinds of pair are exempt: those with a file of a
variant built for an experiment (the directories the script's
`EXPERIMENT_VARIANTS` names, each named by the map's "Experiments"
section; a batch that starts such a variant adds its directory), and
those of the cubical rungs' normalization, the `Nbe*`, `Eval*` and
`Gluing*` files and C5's `Soundness.v` and `FaceNormalization.v`, up
to C5's Norm, which went on by copy and edit and was done on
2026-11-19; the latter exemption ends for anything begun after C5's Norm, so a later
system's normalization takes no exemption. The near-copy warning of
the cubical chain above stays as it is.

**A system is features plus an assembly** (owner recommendations of
2026-11-16, item 6, [`../process/decisions.md`](../process/decisions.md)).
A system's directory holds its assembly: its closed syntax, judgments
and relations; the instances, or rows, of each feature's interface;
and the proofs that dispatch to shared cases. A statement that holds
for another system belongs in a library. A batch that adds a system
reports the size of its assembly, in lines.

**Extract at the second user, written as a feature from the first**
(same recommendations, item 7). A feature moves into a library when a
second system needs it with the same statements. Until then its files
stay in their system, written so that they name no other feature's
constructors; a file that needs two features' constructors is an
interaction module, named for both ([`../vision.md`](../vision.md),
"Extension and variation").

**The simple systems and the two families stay apart** (same
recommendations). No batch unifies the binding code of the simple
systems (sections 1 to 5 of the map), or a dependent feature with its
cubical namesake (Π of section 6 with Π of section 7, say), unless the
shared statement has a second user.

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
| `MLTTSigmaId_WeakJ` | `LibLogRel` |
| `MLTTSigmaId_WeakJ_to_MLTTSigmaId` | `MLTTSigmaId_WeakJ`, `MLTTSigmaId` and `LibLogRel`, as a translation |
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
| `LibCert` | nothing |
| `Certificates` | `LibCert`, `LibGrades`, and the systems whose certificates it gives: STLC to Session, D1 to D5 with D2-W and its translation into D2 (`MLTTSigmaId_WeakJ_to_MLTTSigmaId`), C1a to C1c with C1a-Conj and C1b-SNe, C2, C2-Plain, C3, C4, C4-SNe and C5 |

`LibCert` holds the certificates of the map's columns, a `Decider`
for Dec (owner request of 2026-10-22), the records `Consistent`,
`NonDegenerate` and `Canonical` for Cons and the record `Normalizing`
for Norm (owner request of 2026-11-16). `Certificates` gives one
certificate for each `present` cell they cover, from the cell's
theorems, so it imports the systems it certifies, and nothing imports
it but the audit.
`STLC_NbE` extends `STLC`: its terms, typing and reduction are STLC's,
so it imports STLC's files and adds conversion, normal forms and
normalization by evaluation.
`LibSteps` holds the facts about reduction sequences that hold for any
reduction relation, transitivity and closure under an evaluation
context, which eight systems stated alike until 2026-10-19; Session
uses them for its cut elimination.
`LibGrades` holds the preordered semirings of grades and the grade
vectors over them, which Graded defined and Fuzz restated for its
sensitivities until 2026-10-20, and the vectors at an index that
Graded's usage substitution and NumFuzz's substitution share.
`NumFuzz` imports Fuzz's sensitivities, `Fuzz/Grade.v` and their
semiring instance in `Fuzz/Sensitivity.v`, the weighted sums of
distances in `Fuzz/Metric.v`, and the decider of their order in
`Fuzz/SensInference.v` and of their equality in `Fuzz/Checker.v`,
rather than restating them.
`LibRen` holds the lifting of a renaming of de Bruijn indices under a
binder, and its extensionality, which nine systems with unscoped terms
stated alike until 2026-10-20.
`MLTTSigmaId` is D2, the second rung of the ladder. Its terms have
constructors that D1's lack, so a file that mentions terms is restated
in it unless `LibLogRel` holds it generic over the terms; the files
that do not mention terms come from `LibLogRel` too.
`MLTTUniverses` is D3, the third rung, built from D2's files in the
same way. `MLTTUnivalence` is D4, the fourth rung. Its terms
and judgments are D3's, so it imports `MLTTUniverses` whole, as an
extension, and adds only the axioms it assumes in the context, which
it takes from `LibLogRel` at D3's terms, as D5 does at its own.
`MLTTTarget` is D5, the target. Its terms add unit, booleans and sums
to D3's, so it is built from D3's files as D3 was built from D2's.
`MLTTSigmaId_WeakJ` is D2-W, the variant of D2 with weak J. Its terms
add J's propositional computation rule to D2's, so it is built from
D2's files in the same way. `LibLogRel` holds the files of LogRel-Coq
that do not mention terms (`Utils`, `Tactics`, `PackedPER`, the PER
tactics, `AutoSubst/core`, `AutoSubst/unscoped` and
`Syntax/BasicAst`), the parts of its syntax files that mention neither
terms nor contexts, and parts made generic over the terms
(`Syntax/ContextAccess`, the relation `in_ctx`, and
`Syntax/WellWeakening` and `Syntax/WellWeakeningLemmas`, the
well-formed weakenings, over the renaming laws of
`Syntax/RenamingLaws`); D1 to D5 and D2-W
import them from it, D3 and D5 all but `Syntax/BasicAst`, which they
restate. Until 2026-10-19 these files were in `MLTT`, or copied in each
system, and imported from there; moving them is the deduplication the
backlog lists. `MLTTSigmaId_WeakJ_to_MLTTSigmaId`
translates D2-W into D2, to prove D2-W's consistency from D2's.
`CartesianInterval` is C1a, the Cartesian interval and its
cofibrations, the first sub-row of the cubical branch; the later rows
state their rules over its entailment.
`CartesianInterval_Conj` is C1a-Conj, the variant that runs the
experiment "Swan's identity type in Cartesian cubical type theory":
C1a's cofibrations with conjunction and the equality of interprovable
cofibrations, over C1a's dimension terms, whose names for cofibrations
it shadows.
`LibCubical` holds what the cubical rows restate from each other, made
generic over the terms and the judgments, which each row takes at its
own operations, judgments and rules (owner request of 2026-10-22): the
laws of substitution, renaming and contexts that the rows derive from
their inductions over their syntax; the judgments at an instance by a
unifier; the premises of Kan composition and the typing of systems,
filling and coercion and of the right sides of the Kan equations of
the type formers; the typing of equivalences and their fibers; and,
generic over each row's computability too, the parts of open
computability that the rows restate, such as computable substitutions.
Each row takes the parts its syntax has, from C1b on. Since a library
imports no system, it is generic over C1a's dimension terms and
cofibrations too.
`CartesianPaths` is C1b, which extends C1a with path types and Kan
composition over booleans; its judgments use C1a's cofibrations and
entailment, so it imports them as an extension.
`CartesianPaths_SNe` is C1b-SNe, the variant of C1b that runs the
experiment "Cubical normalization": a fragment of C1b's terms with its
own judgments, without cofibrations, so it imports C1b's syntax and
its laws but not C1b's judgments.
`CartesianPiSigma` is C1c, which extends C1b with Π and Σ types. Its
terms are C1b's with more constructors, so it restates C1b's syntax
and judgments over its own terms and imports C1a, as C1b does.
`CartesianGlue` is C2, which extends C1c with Glue types; for the
same reason it restates C1c's syntax and judgments over its own terms
and imports C1a. `CartesianCircle` is C3, which extends C2 with the
circle, and restates C2's syntax and judgments in the same way.
`CartesianUniverses` is C4, which extends C3 with universes, and
restates C3's syntax and judgments in the same way.
`CartesianUniverses_SNe` is C4-SNe, the variant that runs the
experiment "Injectivity under a cubical universe": C1b-SNe's fragment
with one universe of codes, over C4's terms with its own judgments, so
it imports C4's syntax and its laws but not C4's judgments.
`CartesianTarget` is C5, which extends C4 with natural numbers, the
empty type, unit, binary sums and an identity type, and restates C4's
syntax and judgments in the same way, over C1a-Conj's cofibrations,
whose conjunction the identity type needs; it imports C1a for the
dimension terms' laws that C1a-Conj does not restate.
`CartesianGlue_Plain` is C2-Plain, the variant that runs the
experiment "Lifting plainness from C2's Dec": C2's fragment of
booleans, `if` and Glue types, over C2's terms with its own judgments,
so it imports C2's syntax and its laws but not C2's judgments, and
C2's normalization function only to compare it with its own.

**Why sharing is allowed.** Until 2026-10-19 every system restated
every file that mentions its terms, so that a change to one system
could not break another and binders could be compared across systems.
The dependent ladder made the cost plain: `MLTT`, `MLTTSigmaId` and
`MLTTSigmaId_WeakJ` are near-copies, about 75,000 lines together
(counted with `wc -l` on 2026-10-19), and by a line diff about 96% of
`MLTTSigmaId_WeakJ`'s lines are unchanged from `MLTTSigmaId`. The owner decided on 2026-10-19 to allow sharing
without requiring it; the preference for a common library over imports
between systems follows the owner's suggestion of the same day. The rules above keep what independence protected: a
shared file's statements hold unchanged in each system that imports
it, and each system's audit still covers everything its theorems use.
Restating stays the right choice where binders or techniques are what
an experiment compares. Existing systems are not refactored by this
decision; deduplicating them is ordinary candidate work.
