# Design: growing a family of type systems

This document says what Loquat builds, which problems that kind of
artifact meets as it grows, which design decisions address them, and
what the literature says about both. It describes the design at
`1de220f1` (2026-11-13). It decides nothing: the rules are in
[`standards/`](standards/), the decisions with their dates and reasons
are entries in [`process/decisions.md`](process/decisions.md), and the
full citations are in [`product-line-review.md`](product-line-review.md),
"References", and [`literature.md`](literature.md). A section of that
review is cited below as "review" with its heading.

"Grounding" below names the published work a decision agrees with or
departs from. It is not always the reason the decision was made: the
rules on ownership, libraries and copies date from 2026-10-18 to
2026-10-22 and came from what Loquat's own copies had cost, and the
review was written on 2026-11-13. "How the design got here" gives the
reasons in order.

## Summary

1. **Loquat is three things at once:** a product line of formal
   systems, a platform for comparing proof techniques on those systems,
   and a proof library written by unattended agent sessions. Each brings
   a problem of its own.
2. **The central problem is the expression problem, met in proofs.** A
   new type former adds a case to every proof by induction over the
   syntax, and it changes statements too: inversion lemmas, canonical
   forms and the grammar of normal forms grow with each former.
3. **The design answers with closed systems and shared parts.** Each
   system owns its syntax and theorems and is closed where it is
   assembled; shared material lives in libraries, or behind an
   interface that each system implements; variants built to compare a
   technique stay independent; and checks make every identical copy
   visible and stop most new ones.
4. **The literature supports the general shape and is thin where Loquat
   is.** Large mechanized dependent type theories keep one closed
   syntax. The review found no mechanized family of dependent or
   cubical theories that shares code across its members, so starting
   from open designs is an experiment the vision makes on purpose, not
   an application of known practice.
5. **The migration is partway done.** The cubical rungs' identical files
   outside normalization have moved to shared functors. Normalization
   and gluing, about three quarters of the cubical code and of its
   copies, went on by copy and edit until C5's Norm was done; on the
   feature pilot's evidence the owner adopted classes for new library
   code, and C2's to C5's copies are to be converted to them,
   interleaved with other work. Files that differ between rungs stay
   restated with their reasons, and the dependent ladder's deduplication
   was stopped by the owner with its remaining pairs listed.

## What is being built

**A product line.** A product line is a set of products developed from
a common set of core assets in a prescribed way (Clements and
Northrop). Product-line engineering splits the work into building the
assets (domain engineering) and deriving each product from them
(application engineering) (Pohl, Böckle and van der Linden). In Loquat,
each system in the [system map](system-map.md) is a product, and the
`Lib*` directories are the core assets. The map has seven sections:

- Sections 1 to 5 (simple types, polymorphism, substructural and
  graded systems, cost, communication) hold small systems that mostly
  stand alone and share three small libraries.
- Section 6 is a ladder of dependent type theories, D1 to D5, with the
  variant D2-W. It is adapted from LogRel-Coq and shares `LibLogRel`.
- Section 7 is a ladder of Cartesian cubical type theories, C1a to C5,
  sharing `LibCubical`, with variants built for experiments (C1a-Conj,
  C1b-SNe, C2-Plain, C4-SNe).

Product-line work distinguishes features, which a product adds, from
alternatives, which replace part of a product (Apel, Batory, Kästner
and Saake). The vision's "Extension and variation" makes the same
distinction: a rung that adds type formers extends the rung below; a
variant proved another way is an alternative.

**A platform for comparing techniques.** Loquat restates known results
so that techniques can be compared on the same systems
([`vision.md`](vision.md), "Discovery over uniformity"). It follows
POPLmark and POPLmark Reloaded, which set common problems so that
binder representations and proof methods could be compared (Aydemir et
al.; Abel et al.). Each variant records what it cost in a note under
[`experiments/`](experiments/).

**A library written by agents.** Sessions that run unattended write the
proofs in batches, one plan and one commit each
([`../GOAL.md`](../GOAL.md); [`process/README.md`](process/README.md)).
At this commit `theories/` holds 3,282 `.v` files and about 524,000
lines (`git ls-files 'theories/*.v' | xargs cat | wc -l`), written
since 2026-10-18. Ringer, Palmskog, Sergey, Gligoric and Tatlock survey
proof engineering in general ("QED at Large"); the review found no
study of duplication or maintenance in agent-written proof libraries
(review, "Agents").

## How the code is organized

**One directory per product.** `theories/` has 38 directories at this
commit: 30 systems, six libraries, one translation and `Certificates`.
All are in the namespace `Loquat` and one dune build
([`standards/foundation-and-build.md`](standards/foundation-and-build.md)).
The import table of
[`standards/systems-and-layers.md`](standards/systems-and-layers.md)
says what each directory may import, and `scripts/check_standards.py`
fails on any other import.

**How directories relate.**

- A **library** (`Lib*`) holds what several systems share and imports
  no system. It is the preferred way to share: systems stay peers and
  the shared code has one owner.
- An **extension** imports another system whole, because its terms and
  judgments are that system's: D4 imports D3, and `STLC_NbE` imports
  `STLC`.
- A **variant** is a system of its own, named after the original with a
  suffix for its technique, with its own row in the map.
- A **translation** (`<Source>_to_<Target>`) relates two systems, and
  nothing imports it. The one today maps D2-W into D2 to prove D2-W's
  consistency from D2's.

Sharing is allowed, not required: a system may restate everything it
uses. Libraries answer the problem of copies by giving shared material
one home, and keep the dependency graph flat; they are the core assets
of the product-line split (Pohl et al.).

**The libraries.**

| Library | Holds | Since |
| --- | --- | --- |
| `LibSteps` | Facts about reduction sequences that hold for any reduction relation, which eight systems stated alike | 2026-10-19 |
| `LibRen` | Lifting a renaming of de Bruijn indices under a binder, which nine systems stated alike | 2026-10-20 |
| `LibGrades` | Preordered semirings of grades and grade vectors, for Graded, Fuzz and NumFuzz | 2026-10-20 |
| `LibLogRel` | LogRel-Coq's development made generic over the terms and the judgments: generic typing, the logical relation and its laws, validity and the fundamental lemma, which D1 to D5 and D2-W instantiate | 2026-10-19 |
| `LibCubical` | What the cubical rungs restate from each other, generic over their terms and judgments | Asked for 2026-10-22; first file 2026-11-02 |
| `LibCert` | The certificates of the map's columns; `Certificates` gives one for each `present` cell they cover | 2026-10-22 |

**The two ladders differ in origin.** The dependent ladder is adapted
from LogRel-Coq (MIT, commit `9ca549d`), with D3's universes written
here, following McTT. It carries LogRel-Coq's Autosubst 2 output as
plain files, so the generator is not a dependency. Each rung's terms
have constructors that the rung below lacks, so a rung restates every
file that mentions terms; the files that do not are in `LibLogRel`. The
cubical ladder is written here, following the papers the map names.
From C1c on, each rung restates the syntax and judgments of the rung
below over its own terms.

**Inside a system.** A file has one subject and about 250 lines at
most, a header that credits its source, and a row in the system's
ledger ([`standards/file-layout.md`](standards/file-layout.md)). The
vision's four stages (specification, syntactic metatheory, semantic
metatheory, algorithms) describe where a proof sits and bind no
system. Each system chooses its binder representation
([`standards/binders.md`](standards/binders.md)).

**The audit.** Each system's headline theorems are listed in one of
four files under `audit/`, and `make verify` fails if any depends on an
axiom: 2,806 theorems at this commit, by its commit message.

## The problems

### Extension: the expression problem in proofs

A proof by induction is a function over an inductive type, and for such
functions a new case is the hard direction: a new type former adds a
case to every existing proof over the syntax (Wadler's expression
problem; [`vision.md`](vision.md), "Extension and variation"). Proofs
add a second difficulty that programs lack: statements change. An
inversion lemma enumerates a system's constructors, so the lemma that
holds for C4 does not hold for C5, and a larger system's theorems do not
give a smaller one's.

### Copies: clone-and-own

The cheapest way to start a rung is to copy the rung below and edit it,
which product-line work calls clone-and-own. Dubinsky and others
interviewed eleven practitioners on six cloned industrial product
lines: most still favoured cloning for its simplicity and the
independence it gives, and they reported that fixes are hard to
propagate between clones and that maintenance tasks repeat for each
copy (§III.B; those passages read on 2026-11-13). Loquat has met the
same costs
([`plans/cubical-reuse.md`](plans/cubical-reuse.md), "The problem"):

- **A fix is made once per copy.** Commit `29e3dd60` repeats one change
  in three directories.
- **Copies drift.** The duplicate check compares whole files, so a copy
  that has drifted is no longer seen as a copy.
- **What a rung adds is hidden** among the files it shares with the
  rung below.
- **The cost repeats with each rung.** The dependent ladder's copies of
  LogRel-Coq took about 83 commits to make and then to move into
  `LibLogRel` ([`standards/systems-and-layers.md`](standards/systems-and-layers.md),
  "A variant does not copy a sibling").

### Feature interaction

Where two features meet, modularity breaks: Apel and others write that
interactions "counteract feature modularity and compositional
reasoning" (a position paper; §1, opened on 2026-11-13). The review
predicts two hard cases for Loquat (review, "Feature interaction"): a
universe with the codes of each former, since computability at the
universe is defined by recursion over the codes, and Glue with every
other former, which gives each former's injectivity proof a glue case
in Sterling and Angiuli's normalization proof; neutral types, which
universes bring, give it a like case in Sterling's thesis, which adds
the universes (chapter 7, §7.2.2; correction of 2026-11-16 to the
review). Graded type theory
reports a third kind (Abel, Danielsson and Eriksson, Remark A.5): its
authors kept one eliminator to weak Σ-types, because allowing it at
strong Σ-types would have meant changing strong Σ's case of the
logical relation.

### Abstraction against computation

A rung's terms and judgments are closed inductive types, and its proofs
compute on them: `inversion`, `induction`, `cbn` and `simpl` work on
that rung's constructors. A file made generic over an interface loses
this and needs a lemma for each computation. The first pilot measured
the price on one file of 228 lines, `ComGlueLaws.v`: the module type
its proofs need took 84 fields, 52 of them computation rules that `cbn`
had given for free
([`experiments/cubical-reuse.md`](experiments/cubical-reuse.md)).

### Ownership and audit

Each system's headline theorems are audited for axioms, and downstream
files and the audit find lemmas by name. A sharing mechanism that moves
a lemma's name out of the system, or leaves an assumption visible in
`Print Assumptions`, breaks this.

### Agents do not reuse unless made to

Lemmas that LLM provers "learned" for reuse were almost never reused:
of over 20,000 that LEGO-Prover learned, one was reused verbatim, once
(Berlot-Attwell, Rudzicz and Si, Table 1; a workshop paper with small
samples). The review infers that a shared library that is available is
not thereby used (review, "Agents"). Loquat's own record agrees: the
rule against copies of 2026-10-20 did not stop the cubical rungs from
being copied while the exceptions file accepted a reason that every
copy could give ("How the design got here").

### Comparing fairly

A comparison means something only if the theorem and its statement are
fixed across variants and effort is measured well. Lines are a fair
proxy within one team (Staples et al.), proof size grows faster than
statement size (Matichuk et al., on Isabelle), and commits hide the
attempts behind a proof (REPLica; review, "Running comparisons well").

## The decisions

Each entry names the problem it answers, where it is recorded, and its
grounding in the literature.

### Systems own their statements

Each system owns its syntax, judgments and headline theorems, and is
closed where it is assembled. A system may import a file only if every
statement in the file holds unchanged of the importing system; imported
files are not patched; and the audit stays per system
([`vision.md`](vision.md), "Commitments";
[`standards/systems-and-layers.md`](standards/systems-and-layers.md)).

- **Answers:** ownership and audit; feature interaction, since a
  closed system's headline theorems check that every case is covered.
- **Grounding:** the approaches that keep computation on constructors
  all close the syntax where a product is assembled: Coq à la Carte
  generates a flat inductive type per language, FPOP and Rocqet compile
  families to ordinary modules, and Product Lines of Theorems ties the
  knot per product in a new inductive type (review, finding 3). Copying
  a system closes it too, so this grounds the commitment and not any
  one way of sharing.

### Extension starts shared; variation stays independent

A system that extends another starts from shared parts over an
interface and adds the parts its new formers bring; parts for an
interacting pair of features are a module of their own. A variant built
to compare a technique stays independent and may restate what it uses.
These are defaults that say where exploration starts, and closed
designs stay open to experiment ([`vision.md`](vision.md), "Extension
and variation", added on 2026-11-13). Options within one system, such
as the target's undecided features, may be parameters that each theorem
states it needs, a working hypothesis ([`vision.md`](vision.md), "A
shared vocabulary").

- **Answers:** extension, copies and fair comparison.
- **Grounding:** features against alternatives (Apel et al.); a module
  per pair of interacting features, as in Product Lines of Theorems; a
  theorem per feature and one per language, as in 3MT (review, "Feature
  interaction"). Parameters within one system follow MetaRocq's checker
  flags and graded type theory's parameters, which switch rules on and
  off and enter theorems as hypotheses.

### The least powerful mechanism first

A shared part uses the weakest mechanism that captures the reuse:
explicit binders, then a `Section`, then a record (a class only when
inference or overloaded notation is part of the interface), then a
module type with functors when a whole theory is reused over several
implementations ([`plans/cubical-reuse.md`](plans/cubical-reuse.md),
"Choosing the mechanism"). Open syntax and family polymorphism are the
heaviest options and come last.

- **Answers:** abstraction against computation, by paying for
  abstraction only where reuse needs it.
- **Grounding:** the Rocq reference manual's semantics of sections,
  classes and modules; classes as records found by proof search (Sozeau
  and Oury, "First-Class Type Classes", TPHOLs 2008).

### Open syntax is not the default

Loquat's systems do not encode their syntax as an open datatype; the
vision keeps that as "a further experiment, not the default". The
review advises against the encodings that need `-impredicative-set`,
a change of foundation for Loquat: Meta-Theory à la Carte and Modular
Monadic Meta-Theory. Generic Datatypes à la Carte is predicative but
costs about as much as Meta-Theory à la Carte on the same case study,
features of about 1,050 lines against 1,100 (the three papers were
read in full on 2026-11-13; [`literature.md`](literature.md)). Family
polymorphism compiles to ordinary modules, but FPOP and Rocqet do not
run on Rocq 9.1 (review, "Techniques available in Rocq 9.1").

- **Answers:** abstraction against computation; open encodings also
  lose `inversion` and computation on constructors.

### Identical cubical files become functors: route (b)

Files identical across the cubical rungs, outside normalization and
gluing, become functors over module types in `LibCubical`. Each rung
implements the module types in its `Row*.v` files (ten in C4 and in C5)
and takes each shared file with one `Include` line. `Parameter Inline`
is allowed inside a `Module Type` under `theories/LibCubical/` so that
included definitions mention the rung's own constructors (owner
decision of 2026-11-13; part (p3) of
[`plans/cubical-reuse.md`](plans/cubical-reuse.md)).

- **Answers:** copies, for the files that do not change between rungs;
  ownership and audit, since `Include` keeps each lemma's name in the
  rung's own module and `Print Assumptions` on an instantiated lemma
  names no interface field.
- **Why this route:** in the pilot it shared the structure in the
  fewest lines, 1431 against 1656 for a record of operations, route
  (c), and a lemma added to a shared file reaches every rung with no
  rung edit ([`experiments/cubical-reuse.md`](experiments/cubical-reuse.md)).
  Route (e), generating each rung's copy from one template, cost fewer
  lines but takes the rungs' files out of the source tree.
- **Its cost:** the pilot broke even on lines (1431 against 1434 for
  four copies of three files), and so far (p3) has not shrunk the tree:
  from `608251fb`, the commit before it, to this commit the cubical
  directories gained 5,367 lines and lost 4,560 (`git diff --shortstat`
  over `theories/Cartesian*` and `theories/LibCubical`; the 14 commits
  that touch them in that range are all (p3)'s), while 33 of 100
  identical copies left the list. The gain is one place to fix a shared
  file. A shared file that computes gives up computation on
  constructors and adds interface fields.
- **Grounding:** compositional variability, where features are modules
  composed into a product (Kästner, Apel and Kuhlemann); proofs written
  against interfaces stayed maintainable in one project (Woos et al.).

### Files that differ stay restated, with reasons

A file that differs between rungs stays a near-copy. The check warns
on a file that keeps 80% or more of its lines from the same-named file
of a lower rung, unless `scripts/near-copies.txt` lists it with what in
its proofs changes; the near-copies made before the check are listed as
such. Route (g), Product Lines of Theorems' recipe of features with
open recursion and a skeleton proof per rung, was piloted and not
adopted. The owner's reasons
([`experiments/cubical-reuse-route-g.md`](experiments/cubical-reuse-route-g.md);
owner decisions of 2026-11-13, option (d) and route (g)):

- the pilot's slice, five files of syntax, substitution and typing,
  holds about 5,200 lines across C2 to C5 and rarely needed one fix in
  several rungs;
- the pilot measured only the additive step from C2 to C3, not C4's
  universe rules;
- committed generated products state every rule twice, and generating
  them at build time takes files out of the source tree.

With the decision, identical files that route (b) cannot take also stay
restated, each with its reason.

- **Answers:** copies, by making each one state why it exists.
- **Grounding:** Product Lines of Theorems and Coq à la Carte are the
  published precedent for (g). The first treats a core Java calculus;
  the second supports no mutual recursion, which Loquat's syntax needs.
  Managing the clones that remain is its own discipline (Rubin,
  Czarnecki and Chechik; Antkiewicz et al.).

### Checks make copies visible and stop new ones

`scripts/check_standards.py` fails when two files under `theories/` are
identical apart from their headers and imports, unless
`scripts/duplicate-exceptions.txt` lists the pair with a reason; it
also fails on a declaration name defined in two files of one directory.
Two frozen lists stop new exception lines. The list for cubical pairs
outside normalization and gluing
(`scripts/duplicate-exceptions-cubical.txt`) only shrinks: such a file
takes route (b), and that it imports its own rung's modules no longer
counts as a reason. The list for pairs with no cubical file
(`scripts/duplicate-exceptions-other.txt`) gains a line only with an
owner decision. Since 2026-11-16 no new system or feature starts from a
copy: two files of any names, one keeping 80% or more of the other's
body, are a near-copy pair, and the check fails on a new pair unless
the batch that adds it names the library file the copy waits on or
records a boundary, which needs a library attempt first
([`standards/systems-and-layers.md`](standards/systems-and-layers.md)).
Two kinds of pair are exempt: those of a variant built for an
experiment, and those of the cubical rungs' normalization and gluing up
to C5's Norm, which finishes by copy and edit. That exemption ends with
C5's Norm: anything begun after it, a later rung's normalization
included, follows the rule.

- **Answers:** agents do not reuse unless made to.
- **Grounding:** the Library Learning result above, and the review's
  conclusion that a rule and a check must make sessions use shared
  parts (review, "Agents"). The rule itself is older than both: the
  owner asked for it on 2026-10-20, after the dependent ladder's
  copies.

### Migrate step by step, after pilots

Shared parts are extracted from the existing copies one file at a time,
with a pilot before each choice of route and the owner deciding on its
evidence. Once part (p3) is done, refactoring is interleaved with other
work, one refactoring batch between every two others
([`process/selecting-work.md`](process/selecting-work.md), "The slots").
The existing rungs are refactored too, not only new ones: (p3) converts
each identical file in every rung that holds a copy, and (p6) converts
the normalization of C2 to C5 to classes (owner decision of 2026-11-20).
By the vision's default for extension, a new rung such as C6 starts from
shared parts, not from a copy.

- **Answers:** copies, without stopping the work that adds systems.
- **Grounding:** Krueger's extractive adoption, recovering assets from
  existing products, then proactive adoption for new ones; Antkiewicz
  and others' levels of governance, adopted step by step (review, "What
  kind of thing Loquat is", "Maintaining the family").

### Normalization per type former is an experiment

Whether normalization can be built from features, each with its own
modules over an interface (its clauses, its case of the gluing relation
and of the fundamental lemma, its induction and inversion principles),
which a system puts together, is part (p4) of the reuse plan, whose note
is `experiments/feature-pilot.md`: a pilot of fourteen batches, run
after C5's Norm and before C6, on booleans and Π with their universe
codes first and sums last, with at least one product that is not a
prefix of the others. Its first deliverable is the interface convention,
decided on evidence: the same per-former interface is built both as
classes and as module types on the first stage, and the pilot goes on in
the version its measures favour. A third version, one syntax indexed by
a feature record with each optional former guarded by its feature, is
built beside them as evidence for (p5), through sums (owner decision of
2026-11-19). The pilot stops if adding sums edits a file of the
universe, of Π or of the booleans, or a relation several products share,
or if the hand-written text exceeds the restated fragment by more than a
quarter. Only if it stops does the fallback run: one syntax with each
system a set of flags (route (f)), with its own budget of six batches.
The owner decided on the pilot's evidence on 2026-11-20: version (i),
classes, is the convention for new library code
([`standards/systems-and-layers.md`](standards/systems-and-layers.md)).
C5's Norm finished by copy and edit, the last normalization to take the
copying exemption.

- **Answers:** extension and feature interaction, where they are
  hardest.
- **Grounding:** nothing proves normalization once for a set of type
  formers (review, finding 4). Sterling and Angiuli's cubical
  normalization proof argues connective by connective and closes its
  per-connective constants only at the end, in one inductive type of
  normal forms; it is on paper. Coq à la Carte proves strong
  normalization per feature for a simply typed language: one proof,
  anti-renaming for reduction, has no modular proof, and the closure
  properties of reduction are proved per feature but "are not modular
  in the original sense, because they talk about the specific
  constructors" (pp. 10–11). No mechanized precedent covers a
  dependent theory, so (p4) would be the first (review, suggestion 4).
  Graded type theory is the strongest mechanized precedent for the
  fallback: one closed syntax, maintained and extended.

### Extensibility is a first-rank measure

A route reports the files of existing rungs that an extension had to
edit, and the theorems rebuilt for it, with the aim of none. Routes are
compared on that together with their lines, before build time and
compile attempts, and none is ruled out by it
([`plans/cubical-reuse.md`](plans/cubical-reuse.md), "Extensibility, a
first-rank measure"). Experiment notes prove the same properties in
each variant, or say which differ. The reuse plan's build time is not
measured by dedicated timing builds (owner request of 2026-11-13).

- **Answers:** comparing fairly.
- **Grounding:** review, "Running comparisons well".

## How the design got here

- **2026-10-18.** The repository begins. Systems share code only by
  extension, and every system restates every file that mentions its
  terms, so that a change to one cannot break another and binder
  representations can be compared.
- **2026-10-19.** The owner allows sharing without requiring it, and
  prefers a library to imports between systems. The dependent ladder
  had made the cost plain: D1, D2 and D2-W were near-copies, about
  75,000 lines together, with about 96% of D2-W's lines unchanged from
  D2's ([`standards/systems-and-layers.md`](standards/systems-and-layers.md),
  "Why sharing is allowed"). `LibSteps` and `LibLogRel` begin, and
  deduplicating the ladder becomes standing work. The owner adds the
  cubical branch the same day.
- **2026-10-20.** The owner asks that no variant or rung copy a
  sibling's file, after the ladder's copies. The duplicate check
  begins, with 182 files of the dependent ladder listed as exceptions.
  `LibRen` and `LibGrades` begin.
- **2026-10-22.** The owner asks that what the cubical rungs restate
  from each other be made generic in `LibCubical`. C2, C3 and C4 begin
  that day, each from the files of the rung below. `LibCubical` gets
  its first file on 2026-11-02 and grows one file at a time, each
  taking its operations and rules as section variables.
- **2026-11-07 to 2026-11-12.** C5 begins from C4's files. The reuse
  plan then counts 235 identical cubical pairs, 136 of them
  normalization or gluing files. The rule of 2026-10-20 had not stopped
  them: the exceptions file accepted "imports its own rung's modules"
  as a reason, and every cubical copy could give it.
- **2026-11-13.** The vision gains "Extension and variation", the
  review is written, and two pilots run. The owner then makes the
  decisions of the reuse plan described above, among them option (d),
  which closes that reason.

In Krueger's terms Loquat grew reactively, copying and extracting after
reviews; the reuse plan moves it to extractive adoption for C2 to C5
and proactive adoption for C6 (review, "What kind of thing Loquat is").

## How well grounded the design is

Four judgments, from the review and the sources read in full on
2026-11-13:

- **Moderate where the literature exists.** The review rates the
  evidence for extracting step by step as moderate (industrial case
  studies), and for a closed syntax per product with shared lemmas over
  an interface as moderate, with none of it on dependent theories or
  normalization. Enforcing reuse by checks rests on one workshop paper
  about LLM provers and on Loquat's own record.
- **Thin where Loquat works.** The modular metatheories found are for
  mini-ML variants and a 28-language monadic family. The mechanized
  dependent developments Loquat follows or compares itself with,
  LogRel-Coq, MetaRocq and graded type theory, each keep one closed
  syntax. Starting from open designs is therefore a research bet that
  the vision makes on purpose, not established practice.
- **The adopted route trades computation for one place to fix.** Route
  (b) shares structure but needs lemmas where proofs computed. The
  literature's recipe that keeps computation, route (g), was declined
  on local evidence.
- **The review read few sources in full.** Its network did not reach
  most full texts, so many of its claims come from abstracts and
  records (review, "Method and limits"). Read in full: Sterling and
  Angiuli, Product Lines of Theorems, FPOP, Rocqet, and the seven
  sources added on 2026-11-13. For this document two more were opened
  for the passages cited above, Dubinsky and others and Apel and
  others; the other product-line and proof-engineering sources are
  cited as the review reports them.

## Where it stands

At `1de220f1`, counted over the `identical` lines of
`scripts/duplicate-exceptions.txt` (one line for each copy beyond the
first), split by whether a file is in `Cartesian*` or `LibCubical` and
whether its name begins `Nbe`, `Eval` or `Gluing`, and over the lines
of `scripts/near-copies.txt`:

| Copies | Entries | Status |
| --- | --- | --- |
| Cubical, outside normalization and gluing | 67 | Frozen; leaving through route (b), part (p3) |
| Cubical normalization and gluing | 214 | Allowed up to C5's Norm, no further; converted to classes by (p6)'s second item (owner, 2026-11-20) |
| No cubical file (D1 to D5, D2-W) | 209 | Frozen; deduplication into `LibLogRel`, (p6)'s first item, stopped by the owner on 2026-11-19 |
| Cubical near-copies | 313 | Listed with reasons; 226 are normalization or gluing |

Open questions:

- **Normalization and gluing.** These files are 73% of the lines of C1c
  to C5 (234,884 of 320,707, by `wc -l`) and 76% of their identical
  copies (214 of 281), so they are copied about as often as the rest;
  they are most of the copies because they are most of the code. C5's
  normalization was built by copying C4's. They are to be converted to
  classes by (p6)'s second item (owner, 2026-11-20).
- **The interface's shape.** The plan first described rows by layer and
  type former; route (b)'s interface was built as one module type per
  shared file. `LibCubical` has 492 `Parameter Inline` declarations
  under 314 distinct leading names (`git grep '^ *Parameter Inline'`),
  so up to a third repeat a name that another module type declares.
  The experiment "Rows by layer"
  ([`experiments/rows-by-layer.md`](experiments/rows-by-layer.md))
  re-cut the rows by layer and concluded on 2026-11-13 that a file
  converted on the layers still needs a new row and fields moved down,
  so the per-file rows stay.
- **Statements that grow.** Inversion lemmas, canonical forms and
  normal forms stay per rung under every route Loquat has adopted.
- **The dependent ladder.** The deduplication begun on 2026-10-19, the
  first item of the reuse plan's part (p6), was stopped by the owner on
  2026-11-19; its copies that remain are the frozen lines of
  `scripts/duplicate-exceptions-other.txt`
  ([`process/backlog.md`](process/backlog.md)).

## Where each part is recorded

| Document | Holds |
| --- | --- |
| [`vision.md`](vision.md) | The purpose, the commitments, and the defaults for extension and variation |
| [`standards/systems-and-layers.md`](standards/systems-and-layers.md) | The rules for sharing, the import table, the duplicate checks |
| [`standards/directories.md`](standards/directories.md) | What each directory holds and why it imports what it does |
| [`plans/cubical-reuse.md`](plans/cubical-reuse.md) | The reuse problem, the routes and the parts; deleted when its last part lands |
| [`process/decisions.md`](process/decisions.md) and its archive, [`process/decisions-archive.md`](process/decisions-archive.md) | Open decisions; in the archive, each decision up to 2026-11-20 with its date and reasons |
| [`experiments/`](experiments/) | The pilots' measurements |
| [`product-line-review.md`](product-line-review.md) | The literature review and its references |
| [`literature.md`](literature.md) | The wider bibliography |

This document is dated, not maintained: it describes the design at the
commit named at the top. When the design changes enough that it
misleads, a batch rewrites it at a new commit.
