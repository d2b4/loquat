# System map

This map lists the systems Loquat plans to cover and how far each
property of each system is proved. Work is chosen from it
(`docs/process/selecting-work.md`), and each batch of work that lands
on `main` updates the cells it changed.

**States.**

- `present`: proved without axioms and listed in an audit file
  (`audit/Assumptions.v`, or `audit/Dependent.v` and
  `audit/DependentDec.v` for section 6, or `audit/Cubical.v` for
  section 7).
- `partial`: proved for a fragment, or with a `TODO: stuck` stub; the
  notes say which.
- `absent`: not started.
- `n/a`: the property does not apply to the system.

`audit/cells.txt` names the audit entries of each `present` cell but
Spec, whose examples are checked by compiling, and of `partial` cells
where they exist; `scripts/check_map.py`, run by `make verify`, fails
on a `present` cell without a line there, on an entry no audit file
prints, and on a line for a cell that is neither (owner request of
2026-10-20). A `present` Dec cell names one certificate of
`Certificates`, a record of `LibCert` over its system's own judgment,
whose domain holds any restriction of what it decides; the check
fails otherwise (owner request of 2026-10-22). A `present` Cons cell
names at least one, typed by a Cons record of `LibCert` over its
system's own judgment, and its text says the word of each record its
certificates have ("consistency" for `Consistent`, "non-degeneracy"
for `NonDegenerate`, "canonicity" for `Canonical`) and no other
record's (owner request of 2026-11-16). A line of `audit/cells.txt`
names its certificates before its other entries, and no entry whose
last name starts with `_` (the same request). It also warns when a row built from another's files, D4
or D5 from D3, has a cell behind the base row's.

**Notes.** A row's notes, under its section's table, say only what the
map alone can say: the row's route and source, and how it departs from
the source; what a `partial` covers, or what an `absent` waits on;
decisions, one line each, with the date, who decided, and where the
reasoning lives; and open questions. They list no lemmas or files and
do not explain proofs: the audit files hold the headline theorems, and
each file's header explains that file. Each row's notes stay within
15 lines (owner request of 2026-10-20), and `scripts/check_map.py`
fails on a row over the limit. It counts a bullet for the row the
bullet starts by naming (its ID, or, without one, its directory), for
the row before when it starts "Its", for the first, second, ... row of
its section when it starts "In the first row" or "The second row", and
for a section's one row when it starts "The row"; other bullets are the
section's.

**Properties.** Each column is a property from the shared vocabulary in
[`vision.md`](vision.md). The Layer column names the vision's stage
where such a proof usually sits. The `Layer:` field of a file header
uses these names, and `syntax` for files that define terms and
substitution.

| Column | Property | Layer |
| --- | --- | --- |
| Spec | Syntax, typing and reduction or equality, with examples | specification |
| Stab | Typing stable under renaming and substitution | syntactic metatheory |
| Safe | Preservation (or subject reduction) and progress | syntactic metatheory |
| Norm | Normalization, weak or strong, with the method noted in the cell | semantic metatheory |
| Cons | Consistency or canonicity | semantic metatheory |
| Bound | Soundness of the system's resource, cost or error bound | semantic metatheory |
| Dec | Decidable type checking, by a checker proved sound and complete | algorithms |

## 1. Simple types

The baseline: each property in its simplest form.

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| STLC with booleans (`STLC/`) | present | present | present | present (weak, CBV, Tait) | present (canonicity) | n/a | present |
| STLC with products, sums and natural numbers (System T, `SystemT/`) | present | present | present | present (weak, CBV, Tait) | present (canonicity) | n/a | present |
| STLC with booleans, intrinsically typed (`STLC_Intrinsic/`) | present | present (by construction) | present (preservation by construction) | present (weak, CBV, Tait) | present (canonicity) | n/a | present (elaboration) |
| STLC with booleans, scope-indexed (`STLC_Scoped/`) | present | present | present | present (weak, CBV, Tait) | present (canonicity) | n/a | present |
| STLC with booleans, normalized by evaluation (`STLC_NbE/`) | present | present | present | present (βη, open terms, NbE) | present (canonicity, for conversion) | n/a | present (synthesis into derivations) |

Notes.
- STLC follows Pierce's Types and Programming Languages, with
  call-by-value reduction; it also proves reduction deterministic and
  types unique. Its Cons is canonicity for booleans, and its Dec a
  checker that synthesizes a type, proved sound and complete.
- SystemT is Gödel's T in Harper's presentation, with products and
  sums. Every term synthesizes its type, so its Dec is a synthesizing
  checker like STLC's and types are unique. Its Norm extends STLC's
  Tait relation to products, sums and the recursor, and its Cons is
  canonicity for natural numbers.
- `STLC_Intrinsic`, `STLC_Scoped` and `STLC_NbE` are variants of STLC
  built for the experiments below on intrinsic typing, binder
  representation and normalization technique; each experiment's
  write-up in `docs/experiments/` compares its variant with STLC.
- `STLC_Intrinsic` indexes terms by their context and type and has no
  typing judgment, so its Stab and preservation hold by construction;
  its Dec elaborates annotated untyped terms into typed ones.
- `STLC_Scoped` indexes terms by their scope, so closing substitutions
  need no closedness conditions; its proofs follow STLC's.
- `STLC_NbE` shares STLC's syntax, typing and Safe, and adds a typed
  βη-conversion, with η for functions and none for booleans. Its Norm
  computes the η-long β-normal form of every typed open term by
  evaluation into a Kripke model and readback, and is stated for
  conversion, since the relation needs no reduction. Its Cons is
  canonicity for conversion, read off the normal forms; its Dec is
  STLC's checker returning the derivation that evaluation needs, so
  normalization is a function on terms.
- Open: uniqueness of normal forms for `STLC_NbE`, which would decide
  its conversion and show that `tru` and `fls` are not convertible.

## 2. Polymorphism

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| System F (Church-style, `SystemF/`) | present | present | present | present (weak, CBV, Girard) | present (consistency; a closed Church boolean selects one of its arguments) | n/a | present |

Notes.
- SystemF is Church-style System F in Pierce's presentation, with de
  Bruijn indices for type and term variables and call-by-value
  reduction. Its Stab includes stability under type substitution,
  which preservation needs for type application.
- Its Norm uses Girard's reducibility candidates, the map's first
  logical relation that quantifies over relations, read call-by-value
  so that candidates need no closure conditions. Its Cons comes from
  the same relation by choosing candidates: no closed term has type
  `∀X. X`, and a closed Church boolean selects one of its arguments.
- Its Dec relies on the terms carrying their types: in Curry style,
  without them, type checking is undecidable (Wells 1999).

## 3. Substructural and graded systems

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Linear λ-calculus (multiplicative, `Linear/`) | present | present | present (closed terms) | present (CBV, size decrease) | n/a | present (usage, step bound) | present |
| Graded λ-calculus over a semiring of grades (`Graded/`) | present | present | present | present (weak, CBV, Tait) | n/a | present (usage preserved by reduction) | present (usage inference) |
| Fuzz-style sensitivity types (`Fuzz/`) | present | present | present | present (weak, CBV, Tait) | n/a | present (metric preservation) | present (sensitivity inference) |
| NumFuzz-style rounding-error types (`NumFuzz/`) | present | present (weakening, substitution of values) | present (preservation, progress, determinism) | present (weak, CBV, Tait) | n/a | present (error soundness, binary logical relation) | present (annotated typing, strict bounds) |

Notes.
- Bound is the resource property. For the linear and graded calculi,
  each variable is used as its grade says. For Fuzz, functions are as
  sensitive as their types say (metric preservation). For NumFuzz,
  floating-point results lie within the typed error of the exact ones.
- Linear is the multiplicative linear λ-calculus (⊸, ⊗ and 1) in
  Walker's presentation, with contexts of one length split pointwise.
  Its Safe is for closed terms, as call-by-value evaluation needs. Its
  Bound is exact usage of each available variable and a bound on
  reduction sequences by the term's size, from which its Norm follows
  with no logical relation.
- Graded takes the grade semiring as a parameter, so the linear,
  affine and counting systems are instances of one proof. It has
  graded functions and a graded box. As in `graded-type-theory`, typing
  checks types only and a separate usage judgment over grade vectors
  says how each variable is used; its Dec infers the vector a term
  uses rather than guessing one, for semirings with decidable equality
  and order, and its certificate's domain is the grade vectors as long
  as the context.
- Fuzz is the terminating core of Reed and Pierce's calculus: numbers,
  `⊸`, `⊗` and `!s`, without recursive types, sums or general
  recursion, so its logical relation needs no step indexing; the
  eliminations of `⊗` and `!s` take the paper's factor `r` as 1.
  Sensitivities are the nonnegative rationals with infinity, on the
  standard library's `Qc`, since its reals rest on axioms; they are an
  instance of Graded's semiring record, shared in `LibGrades`. Its
  Norm and Dec are Graded's, with the order reversed in the checker.
- NumFuzz follows Kellison and Hsu (arXiv 2405.04612v2): Fuzz's types
  with unit, sums, a cartesian product and a monad `M u` graded by
  rounding error, over let-normal terms. Numbers, operations and
  rounding are parameters, as in the paper, so the headline theorems
  stay closed (owner decision of 2026-10-19: no Flocq or Stdlib reals,
  which carry axioms; the proof needs only a relative-error bound). Its
  Bound is the paper's error soundness (Corollary 4.20, p. 22), by a
  binary logical relation instead of a metric semantics.
- NumFuzz's typing is one judgment, not Fuzz's two; its reduction
  always rounds, and a sequence runs its bound term in place, without
  Fig. 3's reassociation (2026-10-20; reasons in `Typing.v`'s header).
- NumFuzz's Dec annotates injections and binders, and decides with
  strict lower bounds (owner decision of 2026-10-21): else a checker
  must guess types, and the `s > 0` premises of Let and Case leave
  infima no derivation attains.
- A literature search on 2026-10-17 found no mechanized soundness
  proof of Fuzz or NumFuzz, so these rows are planned as new
  mechanizations of the published paper proofs. A mechanization found
  later would be adapted or followed instead.

## 4. Cost

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| λ-calculus with a cost monad and step counting (`Cost/`) | present | present | present | present (weak, CBV, Tait) | present (canonicity) | present (ticks within the bound) | present (synthesis of patterns of types) |
| Amortized resource analysis, linear potential (`AARA/`) | present | present | present | n/a | n/a | present (cost within the bound) | present (finite search over splits) |

Notes.
- In the first row, Bound means that the counted cost bounds the number
  of steps the operational semantics takes.
- Cost has booleans, functions and a monad graded by cost, after
  Danielsson's annotated monad: `TM n A` holds computations that
  return an `A` after counting at most `n` steps, and a computation's
  bound may be weakened. Pure reduction is call-by-value and free, and
  a separate execution relation counts one step per `tick`. Its Norm
  needs a logical relation because pure β-reduction is free, and its
  Cons covers both pure terms and executed computations.
- Cost's Dec synthesizes a pattern standing for all the types of a
  term, since weakening bounds makes types not unique. `bind` carries
  the type of the value it binds (decided 2026-10-20 by the batch that
  added it, as AARA's binders do; the reason is in the checker's
  header).
- The second row follows the type system of Hoffmann, Aehlig and
  Hofmann, which attaches potentials to types.
- AARA is first-order, after Hofmann and Jost: booleans, pairs and
  lists with a potential per element, calls to a signature of
  recursive functions, and `tick` for cost. Reduction substitutes
  closed values, typed at a cost equal to their potential, so Stab is
  weakening and substitution of a closed value, and Bound is proved
  syntactically, for every finite prefix of a run. With general
  recursion programs may diverge, so Norm is n/a. Its Dec checks a
  given bound with binders annotated, by a finite search; inferring
  potentials by linear programming, as the papers do, is not
  attempted.
- Work and span bounds for parallel evaluation, as in Niu, Sterling,
  Grodin and Harper's cost-aware logical framework, can be added to
  these rows later.

## 5. Communication

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Binary session types, classical processes (`Session/`) | present | present | present (preservation, communication safety) | present (top-level cut elimination, hereditary predicate) | present (consistency: no closed process) | present (deadlock freedom) | present (split by free channels) |

Notes. Bound is deadlock freedom. This section starts with the binary
case because the multiparty theory is harder to get right: Scalas and
Yoshida report flaws in the classic multiparty safety proofs, and
Tirore, Bengtson and Carbone mechanize subject reduction for a revised
theory (`literature.md`).

- The row follows Wadler's classical processes: session types are the
  multiplicative and additive propositions of classical linear logic,
  and processes are typed by one-sided sequents. Forwarding, the units
  0 and ⊤, the exponentials and the quantifiers are left out. Contexts are total
  functions from channels to optional types. Reduction is top-level
  cut reduction.
- Its Safe is preservation and communication safety, and its Bound is
  deadlock freedom, about open processes, since its Cons is that no
  process is typed in the empty context, by the two-valued model of
  linear logic. Its Norm is Wadler's top-level cut elimination, whose
  proof Wadler sketches.
- Its Dec splits a context by the channels that occur on each side,
  where Linear's checker passes leftover variables on; its
  certificate's domain is the contexts whose channels lie below a
  bound.

## 6. Dependent types, toward the target

Each rung adds to the one before; the last row is a variant of D2,
not a rung. The equality judgment is typed and includes η from the
first rung on (`vision.md`).

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| D1. MLTT core: Π with η, one universe, natural numbers, empty type (`MLTT/`) | present | present | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, canonicity) | n/a | present (decision procedures) |
| D2. D1 with Σ (with η) and identity types with judgmental J (`MLTTSigmaId/`) | present | present | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, canonicity) | n/a | present (decision procedures) |
| D3. D2 with a countable, cumulative hierarchy of Tarski universes with lifts (`MLTTUniverses/`) | present | present (weakening; substitution, by induction on derivations) | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, canonicity) | n/a | present (decision procedures) |
| D4. D3 with univalence and resizing as context variables (`MLTTUnivalence/`) | present | present (D3's, applied in D4's contexts) | present (subject reduction, D3's) | present (weak-head, D3's) | absent | n/a | present (decision procedures, D3's) |
| D5. The target: D4 with unit, booleans and binary sums (`MLTTTarget/`) | present | present (weakening; substitution, by induction on derivations) | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | partial (consistency, canonicity, in the empty context) | n/a | present (decision procedures) |
| D5-Sig. D5 with a global signature of typed axioms, opaque constants and definitions that unfold, by elaboration into D5 (`MLTTTarget/`, its `Signature/`) | present | present (weakening of the signature; instantiation of an axiom, D5's substitution) | present (subject reduction, δ included, D5's through the elaboration) | present (weak-head, δ included, D5's lifted back over the signature) | n/a | n/a | present (decision procedures, D5's on the elaboration) |
| D5-Lvl. D5-Sig with declarations that bind level variables under constraints, judgments by instantiation at every assignment meeting them (`MLTTTarget/`, its `Levels/`) | present | present (level substitution; weakening of the signature; weakening and substitution of the local context) | present (subject reduction, D5's at an instance) | present (weak-head, D5's at an instance; D5-Lvl's reduction terminates) | n/a | n/a | absent |
| D2-W. Variant of D2 with weak J (`MLTTSigmaId_WeakJ/`) | present | present | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, by translation into D2) | n/a | present (decision procedures) |

Notes.
- LogRel-Coq already proves these properties for a theory close to D1
  and D2, and adapting it is the expected route (`vision.md`). In D1 and
  D2, Safe means subject reduction, derived from the logical relation
  as LogRel-Coq derives it.
- D1 is adapted from LogRel-Coq at commit `9ca549d`, with Σ and
  identity types removed (`MLTT/`, ledger file `MLTT.md`); its headline
  theorems are in the sections MLTT (D1) of `audit/Dependent.v` and
  `audit/DependentDec.v`. The route is upstream's: a logical relation
  over a generic typing interface, at several instances. Progress is
  not stated apart from subject reduction, since it is weak-head
  normalisation.
- D1 departs from LogRel-Coq in canonicity, by induction on
  reducibility at `tNat` rather than from deep normalisation, and in
  its checker: decision procedures into a sum type, not functions in a
  partial-function monad. Its untyped conversion, for the typed
  against untyped conversion experiment, is decided by carrying the
  typed decision across.
- D2 is adapted from LogRel-Coq at the same commit as D1, keeping its
  Σ and identity types (`MLTTSigmaId/`, ledger file `MLTTSigmaId.md`);
  its headline theorems are in the sections MLTTSigmaId (D2) of
  `audit/Dependent.v` and `audit/DependentDec.v`, and each file's
  header gives its subject and how it departs from upstream. The route
  is D1's, with upstream's cases for Σ types, η for pairs, identity
  types and J kept at every step. D1's term-independent files were the
  map's first import between two systems; since 2026-10-19 they come
  from the library `LibLogRel`.
- D2 departs from LogRel-Coq where D1 does, in canonicity and in its
  checker; its checker decides conversion by recursion on deep
  normalisation, comparing pairs by their projections.
- D2 keeps LogRel-Coq's judgmental J (decided 2026-10-18), so the
  adaptation stays close to its source; D2-W compares weak J
  (`docs/experiments/judgmental-weak-j.md`).
- D2-W has weak J: J's computation rule on `refl` holds as a
  propositional equality, not a judgmental one. It is listed last so
  that the ladder comes first. It is D2 restated in
  `MLTTSigmaId_WeakJ/` (ledger file `MLTTSigmaId_WeakJ.md`), by D2's
  route; its headline theorems are in the sections MLTTSigmaId_WeakJ
  (D2-W) of `audit/Dependent.v` and `audit/DependentDec.v`.
- D2-W departs from D2 at J alone (decided 2026-10-19 by the batch that
  wrote its Spec): J has no reduction, so it is neutral whatever its
  last argument, and a new neutral term `tIdElimComp` proves its
  computation rule propositionally, taking that rule's place at every
  step from the generic interface to the checker.
- Closed neutral terms exist, so canonicity in D2's sense fails (J on
  `refl` at `ℕ` is a closed neutral of `ℕ`) and is not claimed. Cons is
  consistency by translation into D2 (owner decision of 2026-10-19),
  the collection's first translation between systems, in its own
  directory `MLTTSigmaId_WeakJ_to_MLTTSigmaId/` (ledger file
  `MLTTSigmaId_WeakJ_to_MLTTSigmaId.md`). The comparison with D2 is in
  `docs/experiments/judgmental-weak-j.md`.
- D3 is D2 restated in `MLTTUniverses/` (ledger file
  `MLTTUniverses.md`), its universe à la Russell replaced by Tarski
  universes written here, `U l` for each level with codes decoded by
  `tEl` and cumulativity by lifts (decided 2026-10-18 by the batch that
  wrote them). Its headline theorems are in the sections MLTTUniverses
  (D3) of `audit/Dependent.v` and `audit/DependentDec.v`.
- Its logical relation is McTT's model (owner decision, decisions.md,
  2026-10-19; experiment "Predicative hierarchy for D3's relation"):
  in `Prop`, by recursion on the level, so its results are `inhabited`
  statements. It departs from D2 also in substitution, by induction on
  derivations (decided 2026-10-19), and in soundness of algorithmic
  conversion, by uniqueness of types.
- Its Dec decides the declarative judgments in `inhabited`, under
  `inhabited` preconditions (decided 2026-10-20 by the batch that made
  the intermediate tag an instance).
- D4 is D3's judgments over a context that begins with univalence and
  propositional resizing for each level up to a bound, as closed types
  of D3 assumed as variables (decided 2026-10-19 by the batch that
  wrote them; ledger file `MLTTUnivalence.md`). Univalence is stated as
  the contractibility of the type of equivalences out of a code, after
  the HoTT book's Theorem 5.8.4. Its headline theorems are in the
  sections MLTTUnivalence (D4) of `audit/Dependent.v` and
  `audit/DependentDec.v`.
- D4's Stab, Safe, Norm and Dec are D3's theorems applied in D4's
  contexts, where the axioms stay variables of their types; a term can
  be stuck on an axiom, as the centre of univalence is. Cons is
  `absent`: consistency under the axioms needs a model. Route (owner,
  decisions.md, 2026-11-16): univalence by a translation into C5, whose
  Norm and Cons it needs (not its Dec, 2026-11-18); resizing by a D5 lemma from excluded middle
  and a model on paper.
- D5 is D3 restated in `MLTTTarget/` (ledger file `MLTTTarget.md`) with
  unit (with η, no eliminator), booleans and binary sums, each with a
  code in every universe, over D4's context of axioms, LibLogRel's, at
  D5's terms (formers decided 2026-10-19 by the batch that wrote them).
  Its headline theorems are in the sections MLTTTarget (D5) of
  `audit/Dependent.v` and `audit/DependentDec.v`.
- D5's Stab under substitution is D3's induction on derivations, with
  cases for unit, booleans and sums; functionality in convertible
  substitutions, Safe, Norm and Dec (also after the axioms, as D4's)
  are D3's proofs. Cons is `partial`: under the axioms it takes D4's route.
- D5's logical relation is D3's with cases for unit, booleans and
  sums, whose summands are related in the sum's context only; its
  properties, from escape to inversion, and its introductions are
  D3's proofs, with those of unit, booleans and sums written in their
  form.
- D5-Sig's judgments are D5's of the signature's elaboration: axioms
  and opaque constants become variables of a context, definitions are
  substituted by their bodies, so δ holds and an opaque constant does
  not unfold (decided 2026-11-16 under the reversible-decision rule,
  decisions.md; item 7 of the owner's decision of that day). Stab,
  Safe, Norm and Dec are D5's carried through the elaboration: a
  reduction over a signature unfolds a definition at its head (δ) and
  elaborates to D5's, and normalisation lifts D5's back over the
  signature. Cons is `n/a`: an axiom may be inconsistent, so
  consistency is a property of a signature, not of D5-Sig; relative
  consistency for axiom-free signatures is not stated.
- D5-Lvl follows `docs/plans/d5-levels.md`, by the route of the
  experiment "Level variables for D5, by instantiation": levels, the
  sound decision of entailment between constraints, terms and their
  instance at an assignment, and signatures with their instance at a
  fitting list of uses (`Levels/`). Spec: the judgments hold at every
  fitting list of uses containing one that covers them (decision of
  2026-11-20), with the rules of variables, binders, application, the
  universes, ℕ, codes and lifts, decoding, conversion and constants.
  Stab (level substitution, weakening and substitution of the local
  context, weakening of the signature for terms whose variables are
  local), Safe and Norm are D5's at the instance; Safe's reduction
  takes the steps needing no condition on levels, and terminates on
  typed terms. Cons is `n/a`, as D5-Sig's. Dec is absent: a checker on
  fuel is sound, not complete, comparing decoded types up to levels.
- Whether judgmental J is conservative over weak J, in a theory with
  univalence, is a research question: no development found so far
  proves it. D2 and D2-W are where a comparison can start.
- The Dec certificates of this section's rows decide each declarative
  judgment up to `inhabited`, on the domain of well-formed contexts,
  and of well-formed types for typing; a conversion's inputs carry
  the derivations of its sides, since D3's procedures take them as
  data (decided 2026-10-22 by the batch that wrote them; why in
  `LibCert`'s `TypeDeciders.v`).

## 7. Cubical type theory

A branch beside the ladder, added by the owner's decision of
2026-10-19 (decisions.md): homotopy type theory in which univalence computes
and higher inductive types exist, in Cartesian rather than De Morgan
cubical type theory, because the only normalization proof found is for
the Cartesian theory. Each row is split into sub-nodes before work on
it starts. The rows are written here, following the papers below; no
upstream code is expected, so no license gate applies unless a later
batch adapts code.

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| C1a. The Cartesian interval and its cofibrations: dimension terms, cofibrations closed under equality, disjunction and ∀, and entailment (`CartesianInterval/`) | present | present (weakening, dimension substitution, cut) | n/a | n/a | n/a | n/a | present (decision of entailment) |
| C1a-Conj. Variant of C1a with conjunction of cofibrations and an equality of interprovable ones, the rules Angiuli et al. add for identity types (`CartesianInterval_Conj/`) | present | present (weakening, dimension substitution, cut; equality of cofibrations an equivalence and a congruence, respected by entailment, stable under substitution) | n/a | n/a | n/a | n/a | present (decision of entailment, complete for the cube model, and of the equality of cofibrations) |
| C1b. C1a with path types, coercion and homogeneous composition, over booleans (`CartesianPaths/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution, entailed equality of dimensions) | present (subject reduction, determinism) | present (every term equal to a normal form, under cofibration hypotheses to a normal tree; every type to a normal one on each face; stabilized neutrals, pointwise) | present (non-degeneracy, by a model over two points; canonicity) | n/a | present (decision of equality of terms and of types, by evaluation, under cofibration hypotheses face by face; of typing, by a bidirectional checker) |
| C1b-SNe. Variant of C1b's fragment without Kan composition or cofibrations, normalized with stabilized neutrals (`CartesianPaths_SNe/`) | present | present (dimension substitution, renaming) | present (subject reduction, determinism) | present (every term and type equal to a normal form; stabilized neutrals, pointwise) | present (non-degeneracy, from completeness of evaluation; canonicity, from normalization) | n/a | present (decision of equality of terms and of types, by evaluation; of typing, by a bidirectional checker) |
| C1c. C1b with Π and Σ: the whole of C1, Cartesian cubical type theory without universes (`CartesianPiSigma/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution, entailed equality of dimensions) | present (subject reduction, determinism) | present (every term equal to a normal form, under cofibration hypotheses to a normal tree; every type to a normal one on each face; stabilized neutrals, pointwise) | present (non-degeneracy, in a model of closed terms and from Dec's completeness; canonicity) | n/a | present (decision of equality of terms and of types, by evaluation, under cofibration hypotheses face by face; of typing, by a bidirectional checker, for terms whose λ, pairs, `abort` and systems stand in checking positions) |
| C2. C1 with Glue types and equivalences, with example equivalences and the line of Glue types along one (`CartesianGlue/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution, entailed equality of dimensions) | present (subject reduction, determinism) | present (every term equal to a normal form, under cofibration hypotheses to a normal tree; every type to a normal one on each face; computability of open terms, after Huber) | present (non-degeneracy, from completeness of normalization by evaluation) | n/a | present (decision of equality of terms and types, by evaluation for terms and by inversion for types, under cofibration hypotheses face by face; of typing, by a bidirectional checker, for terms whose λ, pairs, `abort`, systems and `glue` stand in checking positions; with a certificate on those domains) |
| C2-Plain. Variant of C2's fragment of booleans, Glue types and `if`, without Π, Σ, paths or Kan composition, its equivalences pairs of functions of which one acts (`CartesianGlue_Plain/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution) | present (subject reduction, determinism) | present (every typed term and type related to its normal form by evaluation and readback, which is complete; under cofibration hypotheses on each face of them, at its unifier) | present (non-degeneracy and canonicity, from normalization by evaluation) | n/a | present (decision of equality of terms and of types, by evaluation, under cofibration hypotheses face by face; of typing, by a bidirectional checker, for terms whose `abort`, systems and `glue` stand in checking positions; with a certificate on those domains) |
| C3. C2 with the circle, the first higher inductive type (`CartesianCircle/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution, entailed equality of dimensions) | present (subject reduction, determinism) | present (every term equal to a normal form, under cofibration hypotheses to a normal tree; every type to a normal one on each face; computability of open terms, after Huber, at the circle after Sterling and Angiuli) | present (non-degeneracy, from completeness of normalization by evaluation) | n/a | present (decision of equality of terms and types, by evaluation for terms and by inversion for types, under cofibration hypotheses face by face; of typing, by a bidirectional checker, for terms whose λ, pairs, `abort`, systems and `glue` stand in checking positions; with a certificate on those domains) |
| C4. C3 with a cumulative hierarchy of Tarski universes with lifts, as in D3, built the McTT way (`CartesianUniverses/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution, entailed equality of dimensions) | present (subject reduction, determinism) | present (every typed term and type related to its normalization by evaluation, which equal ones share; computability by gluing; under cofibration hypotheses on each face of them, at its unifier) | present (non-degeneracy, from completeness of normalization by evaluation) | n/a | present (decision of equality of terms and types, by normalization by evaluation, under cofibration hypotheses face by face; of typing, by a bidirectional checker on closures, for terms whose λ, pairs, path abstractions, `abort`, systems and `glue` stand in checking positions and whose terms that read a type's head stand under absurd or pointed hypotheses; with a certificate on those domains) |
| C4-SNe. Variant of C4's fragment of booleans, paths and one universe of their codes, without Kan composition or cofibrations: C1b-SNe with a Tarski universe (`CartesianUniverses_SNe/`) | present | present (dimension substitution, renaming) | present (subject reduction, determinism) | present (every term and type equal to its normalization by evaluation, a normal form, which equal ones share; computability at the normal type) | present (non-degeneracy, from completeness of evaluation; canonicity, from normalization) | n/a | present (decision of equality of terms and of types, by evaluation; of typing, by a checker that infers every type) |
| C5. C4 with natural numbers, the empty type, unit and binary sums, and an identity type with judgmental J, the target of a translation of D4 and D5 into the cubical branch (`CartesianTarget/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution, entailed equality of dimensions) | present (subject reduction, determinism) | present (every typed term and type related to its normalization by evaluation, which equal ones share; computability by gluing; under cofibration hypotheses on each face of them, at its unifier) | present (non-degeneracy, from completeness of normalization by evaluation; consistency, no closed term of the empty type, from soundness of normalization by evaluation and the shape of the terms readback writes) | n/a | absent |

- The branch does not depend on D3. It comes after section 6 in map
  order, so it starts only when every started row before it, D4 and
  D5 included, is finished or blocked (owner request of 2026-10-20,
  decisions.md). The first cells are C1's
  Spec, Stab and Safe; then C1's Cons, as canonicity by a computability
  argument in the style of Huber ("Canonicity for Cubical Type Theory",
  arXiv 1607.04156, JAR).
- C1 is split into C1a to C1c, each extending the one before (decided
  2026-10-20 by the batch that wrote C1a); what these notes say of C1
  holds of C1c, the whole of C1.
- C1a follows Angiuli, Brunerie, Coquand, Harper, Hou and Licata
  ("Syntax and models of Cartesian cubical type theory", MSCS 2021,
  §§2.3–2.4), ledger file `CartesianInterval.md`, with unscoped de
  Bruijn dimension variables; its headline theorems are in
  `audit/Cubical.v`. It departs from the paper in two rules: the
  transport rule, which the paper derives, stands for its equality
  reflection and conversion; and a rule that a variable bound by ∀
  equals no term without it, true in the cube model but not derivable
  from the paper's rules (decided 2026-10-20 by the batch that wrote
  Dec; the reason is in `Entailment.v`'s header). With it, entailment
  is decidable and complete for the cube model. It has no reduction,
  so Safe, Norm and Cons do not apply.
- C1a-Conj is the variant of the experiment "Swan's identity type in
  Cartesian cubical type theory" (ledger file
  `CartesianInterval_Conj.md`): C1a's dimension terms, with
  cofibrations of its own closed under conjunction, C1a's rules, and
  the four rules of the paper's §2.16 (p. 454). Equality of
  cofibrations is interprovability, its one rule. Its Dec decides
  entailment by normal forms that are disjunctions of conjunctions of
  equations, with C1a's unifier, and equality as entailment both ways.
- C1b follows the same paper (§§2.4–2.7, 2.10, 2.13), ledger file
  `CartesianPaths.md`, with a primitive heterogeneous composition `com`.
  Its booleans take the paper's second option, after Cohen et al., so
  that equality can be decidable (decided 2026-10-20 by the batch that
  wrote its Spec). Types have no systems and no `abort`.
- C1b's Safe is for Huber's typed weak-head reduction (arXiv
  1607.04156v2, §2). Its Cons is non-degeneracy, by a model over the two
  points 0 and 1, and canonicity, judgmental as Huber's Corollary 4.21
  is (decided 2026-10-20; the reason is in `Computability.v`'s header).
- C1's Norm follows Sterling and Angiuli ("Normalization for Cubical
  Type Theory", LICS 2021, arXiv 2101.11479), which proves
  normalization for Cartesian cubical type theory with Π, Σ, paths,
  Glue and the circle, with decidable equality and injectivity of type
  constructors as corollaries, by a cubical extension of synthetic Tait
  computability; the paper does not describe universes. The
  experiment "Cubical normalization" below (2026-10-20) decided that
  C1b's Norm extends C1b's computability predicates to open terms,
  with Sterling and Angiuli's stabilized neutrals reflected stage by
  stage.
- C1b's Norm: a term under cofibration hypotheses equals a normal tree
  (Huber, Remark 4.18, p. 23); uniqueness of normal forms is unproved.
- C1b's Dec: equality is decided face by face, by evaluation, as the
  experiment on decision below, and gluing (Hu, Jang and Pientka, JFP
  2023, §7; why in `Gluing.v`'s header); typing, by a checker.
- C1b-SNe is that experiment's variant (ledger file
  `CartesianPaths_SNe.md`): C1b's syntax, with its own judgments for
  booleans with a non-dependent `if` and path types, without
  cofibrations; its headline theorems are in `audit/Cubical.v`.
- C1b-SNe's Dec: equality of terms and of types is decided by
  normalization by evaluation (the experiment "Decision of equality
  for cubical normalization" below); typing, by a checker.
- C1c follows the same paper (§§2.8–2.9), ledger file
  `CartesianPiSigma.md`: C1b's rules over terms with Π and Σ, and the
  paper's equations of `com` in Π and Σ. Its Safe is for Huber's typed
  weak-head reduction, with his rules for application and projections
  (arXiv 1607.04156v2, §2, p. 3). Its non-degeneracy is by a model of
  closed terms over the points 0 and 1, related by an untyped
  reduction, since C1b's model of values has no values for functions
  (decided 2026-10-21); the model relates paths by their endpoints.
  Canonicity takes C1b's route, Huber's computability of closed terms.
- C1c's Dec normalizes by evaluation into closures, by a fuel, since
  its `lam` and `pair` carry no types (decided 2026-10-21; why in
  `Evaluation.v`'s header). So typing is decided only for terms whose
  `lam`, pairs, `abort` and systems stand in checking positions
  (decided 2026-10-22 by the batch that wrote the checker).
- The Dec certificates of this section's rows decide each judgment
  itself, a proposition, on the domain of well-formed contexts, and of
  well-formed types for typing; a conversion's inputs carry the
  derivations of its sides and type. C1c's domain of well-formedness
  and typing is also its bidirectional fragment (`LibCert`'s
  `PropDeciders.v`, written 2026-10-22). C2's and C3's domains are
  given: their fragments, which depend on the hypotheses, and for
  conversion all inputs (`PropDecidersOn`, written 2026-10-23; without
  plainness since 2026-11-01).
- C2 follows the same paper (§2.11), ledger file `CartesianGlue.md`:
  C1c's rules with Glue types over its own terms, as one row (decided
  2026-10-22). Its Spec has the paper's equation of `com` in Glue types
  (pp. 448–449), in the paper's steps. Its `unglue` carries its
  argument's cofibration and equivalence, typed, as Sterling and
  Angiuli's implicitly, so Stab needs no presupposition (decided
  2026-10-22). Its Safe is for Huber's typed weak-head reduction with
  his rules for Glue (arXiv 1607.04156v2, §2, p. 3). Dec and Cons
  routes: decisions.md, 2026-10-22. Dec was partial from 2026-10-23
  to 2026-11-01, for plain terms (no Glue type in an `if` motive); its
  checker's fragment checks `glue` and `unglue` only under absurd
  hypotheses or pointed ones not entailing their cofibration.
- C2-Plain is the variant of the experiment "Lifting plainness from
  C2's Dec" below (ledger file `CartesianGlue_Plain.md`): C2's syntax,
  with judgments of its own for the fragment, whose equivalence
  `qeqv f g` has an inverse part `g` that no rule but equality reads,
  as no rule outside Kan composition reads the rest of C2's
  equivalence. Its Safe, for C2's reduction restricted to the
  fragment, and its Cons, from its Norm, are not part of the
  experiment; its note is `docs/experiments/lifting-plainness.md`. Its Norm and Dec are
  the experiments' on (a′), soundness and uniqueness. Norm reaches
  cofibration hypotheses face by face, without C2's normal trees, since
  (a′)'s normal forms are not terms equal to the term normalized. Its
  Dec's checker, beyond the experiments, has C2's fragment for `glue`
  and `unglue`.
- C3 follows Sterling and Angiuli (arXiv 2101.11479v2, Fig. 2, p. 4),
  ledger file `CartesianCircle.md`: C2's rules with the circle's,
  restated over its own terms, as one row, since it adds one type
  former to C2 (decided 2026-10-22 by the batch that wrote its Spec).
  A composition in the circle is their `hcom`, on which `ind` computes
  (Fig. 11, p. 21); their rule that coercion along the circle returns
  its argument has no counterpart, since here coercion is `com` with
  the empty tube. Its Safe is for Huber's typed weak-head reduction
  with C2's rules, where `ind` reduces by Sterling and Angiuli's
  equations and `base`, `loop` and their `fhcom` are values. Its
  computability at the circle is inductive, as their `[S1]` (Fig. 10,
  p. 21), so that `ind` is computable by induction on it (decided
  2026-10-22 by the batch that proved it; why in
  `OpenComputability.v`'s header). Dec, in C2's checker's fragment, was
  partial from 2026-10-31 to 2026-11-01, for plain terms.
- C4 follows Angiuli et al. (MSCS 2021, §2.12, pp. 449–450), ledger file
  `CartesianUniverses.md`: C3's rules restated over terms with
  universes, as one row adding one family of type formers (decided
  2026-10-22 with its syntax). The paper's universes are closed under
  Glue types and composed by a Glue type along a system over
  `α ∨ r = r'`; C3's types have no systems, so a code of a Glue type
  takes a system of codes. Its Safe is for C3's reduction with steps of
  lifts on codes and of `com` in `TU l` to its Glue type; codes are
  values, and `TEl` of a code does not reduce, as C3 reduces no types
  (decided 2026-10-22 with Safe; why in `Reduction.v`'s header). Its
  `E_path_beta` takes the typing of the body, and its lifts' equations
  the premises of the codes' typing rules, so that presupposition needs
  no injectivity (decided 2026-10-22; why in `Typing.v`'s header). Norm
  goes by NbE (decisions.md, 2026-10-22). A Glue code equals its part
  where its cofibration holds (`E_cglue_face`, owner decision of 2026-11-04).
- C4-SNe is the variant of the experiment "Injectivity under a cubical
  universe" below (ledger file `CartesianUniverses_SNe.md`): C4's
  syntax, with C1b-SNe's judgments and one universe `TU 0` of codes of
  booleans and path types, which has no composition and so needs no
  Glue types; its headline theorems are in `audit/Cubical.v`. Its Safe
  and Cons are not part of the experiment. Its Norm is normalization
  by evaluation, sound by computability predicates stated at the
  normal type and complete by a model whose typed readings are normal,
  β-normal but not shown η-long (decided 2026-11-02, decisions.md);
  from it, path types and decodings are injective and `bool`, path
  types and the universe distinct, with no inversion of type
  equality. Its Dec's checker reads path types through normal forms.
  Its `E_path_beta` takes the typing of the body, as C4's, and
  `TE_El_path` the premises of `T_cpath` (2026-10-23, decisions.md).
- C2 has Glue types without universes; no row states univalence.
  C4's universes are Tarski with lifts, as D3's, and Prop-valued in the
  proof, as decided for D3 (decisions.md, 2026-10-19).
- C5 adds D5's other type formers to C4, and an identity type whose J
  computes judgmentally, Swan's (arXiv 1808.00915v1) as Angiuli et al.
  adapt it to Cartesian cubes (MSCS 2021, §2.16, pp. 453–454) (owner
  request of 2026-10-23, relayed). It is the target of a translation of
  D4 and D5 into the cubical branch, the route the owner leans toward
  for D5's consistency: it covers univalence, not propositional
  resizing, which no constructive cubical model is known to validate
  (Uemura, arXiv 1803.06649v3). Natural numbers and sums take
  composition as a formal constructor, as C1 treats `com` at `bool` and
  C3 at the circle. Its identity type follows §2.16, with C1a-Conj's
  rules for cofibrations (experiment of 2026-11-07). Other routes: an indexed inductive family (arXiv 1801.01568v3, §7.6, p. 36;
  Cavallo, CMU-CS-21-100, §5.3, p. 106); path types cannot be identity
  types in some univalent models (Swan, arXiv 1808.00920v3, Theorem
  5.3, p. 15). `docs/literature.md` describes these works.
- Later candidate, C6: higher inductive types beyond the circle
  (propositional truncation, set quotients, pushouts and suspensions),
  preferably by one schema rather than one row each, as Cavallo and
  Harper's schema of indexed cubical inductive types (arXiv
  1801.01568v3, §3, p. 7, with examples in §7), restated for cubical
  type theory in Cavallo's thesis (CMU-CS-21-100, Part II, Chapter 6,
  p. 111). Coquand, Huber and Mörtberg take the De Morgan route (arXiv
  1802.01170v2, §3.3, pp. 13–17). Owner request of 2026-10-23, relayed
  by another session; a candidate, not a row.
- A search on 2026-10-19 found these related results: Coquand, Huber
  and Sattler's homotopy canonicity (arXiv 1902.06572, LMCS 2022); a
  mechanization of synthetic Tait computability in Istari by Li, Yao
  and Harper (arXiv 2509.11418), with canonicity for Π and booleans
  only; one mechanized canonicity proof, in Cubical Agda, for a
  partially univalent 0-truncated variant (arXiv 2005.00260); Orton and
  Pitts's axioms for modelling cubical type theory in a topos (arXiv
  1712.04864), formalized in part in Agda with postulates; XTT
  (Sterling, Angiuli and Gratzer, arXiv 1904.08562), cubical with UIP,
  with canonicity proved and decidability open; higher observational
  type theory, with no formally specified theory as of April 2026;
  displayed type theory (Kolomatskaia and Shulman, 2025); Rzk
  (Kudasov, Sim and Ahrens, arXiv 2607.12207); and two-level type
  theory (Annenkov, Capriotti, Kraus and Sattler, arXiv 1705.03307), a
  possible later rung over D2. As of that search, no mechanized
  normalization or canonicity proof for a full cubical type theory was
  found.

## Features and their libraries

Each type former and shared technique, the systems that have it, and
where its shared part is held: the library file, or the systems whose
own files restate it (owner decision of 2026-11-16, item D of the
follow-up, `docs/process/decisions.md`). A system's syntax and typing
rules are its own in every section; the rows name the metatheory a
library can hold for several systems: renaming, reduction sequences and
grades in sections 1 to 5, the logical relation, validity and
fundamental lemma in section 6, and typing laws, Kan composition and
the open-terms model in section 7. Files are under `theories/`; a
library file named as `X*.v` stands for its family. The table is
updated by the batch that adds a feature, moves one into a library, or
restates one; `scripts/check_map.py` fails on a path in its
library column that names no file, directory or family of files in
the tree, and reads nothing else of it.

| Feature | Systems | Library file | Restated in |
| --- | --- | --- | --- |
| Renaming of de Bruijn terms and its laws | STLC, Linear, Graded, Fuzz, NumFuzz, Cost, AARA, Session, System T, System F; C1b to C5 | `LibRen/Renamings.v` | D1 to D5 and D2-W (each system's `AutoSubst/`, generated) |
| Reduction sequences | STLC and its scoped and intrinsic variants, System T, System F, Graded, Fuzz, NumFuzz, Cost, Session | `LibSteps/Steps.v` | AARA (steps counted, its own) |
| Grades and grade vectors | Graded, Fuzz, NumFuzz | `LibGrades/Grades.v`, `LibGrades/VectorsAt.v` | — |
| Decider certificates | every `present` Dec cell | `LibCert/Decider.v`, `LibCert/PropDeciders.v`, `LibCert/TypeDeciders.v` | — |
| Consistency certificates | every `present` Cons cell | `LibCert/Consistency.v` | — |
| Normalization certificates | every `present` Norm cell | `LibCert/Normalizing.v` | — |
| Generic typing judgments and their per-former classes | D1 to D5, D2-W | `LibLogRel/GenericJudgments.v`, `LibLogRel/TermFormers.v`, `LibLogRel/GenericProperties.v` | — |
| The logical relation and its laws | D1 to D5, D2-W (D4 by D3's) | `LibLogRel/LogRel*.v` (D2, D2-W, and D1's former parts), `LibLogRel/LogRel*Prop.v` (D3, D5) | D1 (its definition and laws) |
| Validity and the fundamental lemma | D1 to D5, D2-W | `LibLogRel/Validity*.v`, `LibLogRel/Fundamental*.v` (D2, D2-W; their `*Prop.v` forms for D3, D5) | D1 |
| Π | D1 to D5, D2-W; C1c to C5 | `LibLogRel/LogRelPi*.v`, `LibLogRel/ValidityIntroPi*.v`, `LibLogRel/FundamentalCasesPi.v`; `LibCubical/ComPiSigmaTypingRow.v`, `LibCubical/OpenKanPiRow.v` (C1c to C3) | D1's validity and fundamental cases |
| Σ | D2 to D5, D2-W; C1c to C5 | `LibLogRel/LogRelSig*.v`, `LibLogRel/ValidityIntroSigma*.v`, `LibLogRel/FundamentalCasesSig.v`; `LibCubical/ComPiSigmaTypingRow.v`, `LibCubical/OpenKanSigmaRow.v` (C2, C3) | C1c's open Kan case |
| Natural numbers | System T; D1 to D5, D2-W; C5 | `LibLogRel/LogRelNat*.v`, `LibLogRel/ValidityIntroNat*.v` | System T; D1's validity and fundamental cases; C5 |
| Empty type | D1 to D5, D2-W; C5 | `LibLogRel/LogRelEmpty*.v`, `LibLogRel/ValidityIntroEmpty*.v` | D1's validity and fundamental cases; C5 |
| Identity types | D2 to D5 (judgmental J), D2-W (weak J); C5 (Swan's) | `LibLogRel/LogRelId*.v`, `LibLogRel/ValidityIntroId*.v`, `LibLogRel/FundamentalCasesId*.v` | C5 |
| Universes and their codes | D1 (one), D3 to D5 (a hierarchy); C4, C5 | `LibLogRel/LogRelUniverse*.v`, `LibLogRel/LogRelIntroCodeParamProp.v`, `LibLogRel/ValidityIntroUniverse*.v`; `LibCubical/ComU.v`, `LibCubical/ComUTyping.v` | C4 and C5's normalization |
| Stability of the declarative judgments under substitution and context conversion | D1 to D5, D2-W (D4 by D3's) | `LibLogRel/SubstProperties.v`, `LibLogRel/SubstBasics.v`, `LibLogRel/SubstStability.v`; `LibLogRel/SubstSingle.v` (D1, D2, D2-W); `LibLogRel/SubstElimSucc.v` (D2, D2-W, D3, D5); `LibLogRel/FundamentalSubst.v`, `LibLogRel/FundamentalSubstTyping.v` (D2, D2-W); `LibLogRel/FundamentalSubstProp.v` (D3, D5) | D1 (stability under substitution, by its own fundamental lemma); D3 and D5 (stability under substitution, by induction on the judgments, and the substitution of one term); the symmetry of context conversion in D1, D2 and D2-W; the type of the recursor's successor case in D1, whose typing interface is its own |
| Consistency and canonicity in the empty context, by the logical relation | D1 to D3, D5 (D2-W by translation into D2) | `LibLogRel/ConsistencyProp.v` (D3, D5) | D1, D2 |
| Weak-head normal forms in `Type` from normalisation in `Prop`, by recursion on accessibility | D3, D5 (D1, D2 and D2-W normalise in `Type` directly) | `LibLogRel/NormalisationType.v` | — |
| Typed reduction: its untyped reduction and conversion, at a convertible type, and its transitivity | D1 to D5, D2-W (D4 by D3's) | `LibLogRel/GenericJudgments.v` (`RedClosureClass`), `LibLogRel/RedClosureProps.v` | D1 to D5, D2-W (its weakening, and its reductions under a former) |
| Booleans | STLC and its variants; D5; C1b to C5 | `LibCubical/OpenTermsRow.v` (C2, C3: the open-terms model's clauses at the booleans and `if`), `LibCubical/ConsistencyRow.v` (C1c to C4: consistency, `true` and `false` not equal) | STLC and its variants, and D5, the one dependent system with booleans (the simple systems and the two families stay apart, `docs/standards/systems-and-layers.md`); each cubical row's typing rules (its assembly) and its normalization (`Nbe*Bool*.v`, `Gluing*Bool*.v`, the subject of part (p4) of `docs/plans/cubical-reuse.md`, copied and edited until C5's Norm); C1b's and C1c's open-terms models |
| Unit and binary sums | NumFuzz; D5; C5 | — | each of them, with no second user in any of the three groups: NumFuzz is the one simple system with unit and sums, D5 the one dependent system (its logical relation's cases, validity and fundamental cases, `MLTTTarget/`), and C5 the one cubical system (its typing, `CartesianTarget/SumTyping.v`, and its normalization, `Nbe*Sum*.v` and `Gluing*Sum*.v`, the subject of part (p4) of `docs/plans/cubical-reuse.md`); the simple systems and the two families stay apart (`docs/standards/systems-and-layers.md`) |
| Univalence and resizing as context variables | D4, D5 | `LibLogRel/UnivalenceAxioms*.v` | — |
| Function extensionality as a context variable, without univalence (weak form, HoTT book Definition 4.9.1; its Cons waits on the route of item 1 of the owner's decision of 2026-11-16) | D5 | `LibLogRel/FunextAxiom*.v` | — |
| Excluded middle for propositions as a context variable, beside univalence, without resizing (HoTT book (3.4.1)), and at the next level implying resizing in the form D4 assumes, every proposition equivalent to one a level down (HoTT book Exercise 3.10, less its equivalence of types of propositions) | D5 | — | D5 (`MLTTTarget/ExcludedMiddle.v`, and the lemma in `MLTTTarget/ExcludedMiddleResize.v`; sums are D5's alone) |
| The interval and its cofibrations | C1a to C5 | C1a's `CartesianInterval/`, read by every cubical row; C1a-Conj's `CartesianInterval_Conj/` for C5 | — |
| Dimension and term substitution | C1b to C5 | `LibCubical/DimSubst.v`, `LibCubical/TermSubst.v` (C1c to C5) | C1b (its term substitution's laws) |
| Kan composition: coercion, composition, filling | C1b to C5 | `LibCubical/KanTyping.v`, `LibCubical/KanSystems.v` (C1b); `LibCubical/KanTypingRow.v`, `LibCubical/KanSystemsRow.v`, `LibCubical/FillTypingRow.v` (C1c to C5) | — |
| Path types | C1b to C5 | `LibCubical/ComPathTyping.v` (C1b), `LibCubical/ComPathTypingRow.v` (C1c to C5), `LibCubical/OpenKanPathRow.v` (C1c to C3), `LibCubical/PathInversionRow.v` (C2, C3) | — |
| Glue types and equivalences | C2, C2-Plain, C3 to C5 | `LibCubical/GlueTypingRow.v`, `LibCubical/WeakGlueTypingRow.v`, `LibCubical/ComGlue*.v`, `LibCubical/Equivalences.v`, `LibCubical/EquivTypingRow.v`, `LibCubical/FiberTypingRow.v` | C2-Plain (its fragment's own rules) |
| The circle | C3 to C5 | `LibCubical/CircleTyping.v` | — |
| The open-terms completeness model | C1b to C3 | `LibCubical/Open*Row.v`, `LibCubical/OpenGlue.v`, `LibCubical/OpenKanGlue.v` (C2, C3; C1c for its formers but Σ) | C1b; C1c's case at Σ |
| Normalization by evaluation and gluing | STLC_NbE; C1b to C5 and their variants | `LibCubical/NbeModel.v`, `LibCubical/NbeKan.v` (C4, C5: the Kan predicate on computations, over classes) | each of them, but for that predicate in C4 and C5: STLC_NbE, the one simple system with it (the simple systems and the cubical family stay apart, `docs/standards/systems-and-layers.md`), and each cubical row (`Nbe*`, `Eval*`, `Gluing*`), whose copies, those identical across rungs among them, option (d) of the owner's decision of 2026-11-13 allowed until C5's Norm; the owner's decision of 2026-11-20 at part (p5) of `docs/plans/cubical-reuse.md`, on the evidence of (p4)'s feature pilot, moves them to classes by (p6)'s item 2, which builds their library |
| Polymorphism | System F | — | System F |

## Experiments

Each experiment compares techniques by building variants of one
system, each in its own directory, and is written up in
`docs/experiments/`. Each line below names the comparison and the
decision it informs. An experiment that informs an upcoming decision
runs before the work that depends on it
(`docs/process/selecting-work.md`). The batch that closes an experiment
deletes its line here, since its note in `docs/experiments/` holds the
result (owner, 2026-11-20). The lines of experiments closed before
that rule leave when a batch next edits this section.

- **Binder representation for the dependent ladder.** STLC or System T
  in locally nameless or scope-indexed form, beside the de Bruijn
  versions, before D1 starts. Informs whether D1 keeps the
  representation of the development it adapts or uses another.
  Done 2026-10-18 with the scope-indexed `STLC_Scoped`
  (`docs/experiments/binder-representation.md`): the variants cost
  about the same, scope indexing removes the closedness conditions,
  and D1 keeps LogRel-Coq's unscoped de Bruijn terms. A locally
  nameless variant was not built.
- **Normalization proof technique.** STLC by normalization by evaluation
  beside the existing Tait proof. Informs how D1 to D3 prove
  normalization (logical relation or evaluation model). Done
  2026-10-18 with `STLC_NbE`
  (`docs/experiments/normalization-technique.md`): NbE cost about twice
  Tait's lines and proved a stronger statement, only its soundness half
  was built, and D1 to D3 keep the logical relation of LogRel-Coq.
- **Intrinsically typed syntax.** STLC with terms indexed by their type
  (`STLC_Intrinsic`), beside `STLC`. Informs whether any later
  non-dependent system, starting with System F, should use it. Done
  2026-10-18 (`docs/experiments/intrinsic-typing.md`): the variants
  cost about the same, and System F keeps extrinsic typing.
- **Typed against untyped conversion.** A small dependent system both
  ways, if D1's adaptation leaves the question open. Informs D3 to D5.
  Done 2026-10-18 on D1 itself, whose algorithmic typing is parametric
  in its conversion (`docs/experiments/typed-untyped-conversion.md`):
  every untyped result after soundness came from the typed ones, so
  D3 to D5 keep typed conversion, and add untyped conversion only for
  a checker that ignores types.
- **Judgmental against weak J.** D2-W beside D2. Informs the
  conservativity question in the section 6 notes; no decision waits on
  it, so it does not run ahead of the ladder. Done 2026-10-19
  (`docs/experiments/judgmental-weak-j.md`): D2-W proves D2's
  properties at about 1.5 % more lines, losing canonicity and proving
  consistency by translation into D2, and D3 to D5 keep judgmental J.
- **Predicative hierarchy for D3's relation.** Small models of a
  logical relation with `U j` for every level, without `Prop`'s
  impredicativity: LogRel-Coq's shape, McTT's model read predicatively,
  `graded-type-theory`'s induction-recursion as an inductive family,
  and codes stratified by ordinal stages. Informs the choice of D3's
  logical relation under the owner decision of 2026-10-19 (decisions.md),
  before D3's Stab. Done 2026-10-19
  (`docs/experiments/predicative-hierarchy.md`): the first three fail
  at the universe case with universe inconsistencies, the staged codes
  get past it but need a fundamental lemma that bounds stages by
  limits over small types, which was not attempted, so D3's relation
  stays blocked on the owner. Settled by the owner the same day
  (decisions.md): D3 takes McTT's model, with `Prop`'s impredicativity
  allowed in the proof.

- **Cubical normalization.** How to encode the interval and the face
  lattice, and whether Loquat's logical relation can carry the
  "stabilized neutrals" of Sterling and Angiuli's proof, on a small
  fragment of C1. Informs how C1's Norm is proved, before it is
  attempted. Done 2026-10-20 with `CartesianPaths_SNe`
  (`docs/experiments/cubical-normalization.md`): with C1a's interval
  and cofibrations, Huber-style predicates over all substitutions of
  dimensions carry them, deciding at each stage between computability
  and a neutral form, so C1b's Norm extends C1b's predicates; judgments
  under cofibrations and composition with a neutral base are left
  open.
- **Decision of equality for cubical normalization.** A normalization
  function by evaluation into values Kripke over substitutions of
  dimensions, on C1b-SNe, with completeness by a model and soundness
  from its Tait normalization. Informs how C1b's Dec gets the
  uniqueness of normal forms that it waits on. Done 2026-10-20
  (`docs/experiments/cubical-decision.md`): equality is decided at
  about three times the lines of C1b-SNe's Norm, with no argument for
  termination and none for boundaries, and C1b's Dec takes the route;
  cofibration hypotheses and `com` are left open.

- **Consistency from Dec, on C1c.** Derive C1c's consistency,
  `~ tm_eq [] [] ttrue tfalse TBool`, from its completeness of
  normalization by evaluation instead of the model over the points
  0 and 1, in a few lines beside the existing proof. Informs route
  (ii) of C2's Cons question (decisions.md, 2026-10-22: consistency from a
  completeness model of Dec), on a system where both proofs exist,
  before C2 or C4 rely on it. One batch. Owner request of 2026-10-22,
  relayed by another session. Done 2026-10-22 with
  `CartesianPiSigma/ConsistencyNbe.v`
  (`docs/experiments/consistency-from-dec.md`): three lines from
  completeness, since `norm` computes on closed constants; route (ii)
  costs C2's completeness model and nothing more, so it waits on C2's
  Dec, and gives consistency without canonicity.
- **Injectivity under a cubical universe.** C1b with one Tarski
  universe whose codes are those of booleans and paths. Its decoding
  can make two types with different heads equal through `TEl`, so
  C3's syntactic inversion of equal types no longer applies. Tests
  whether the injectivity of type formers comes from open
  computability, as LogRel-Coq and McTT get it from their models, or
  needs an argument over codes. Informs C4's Norm, part (n2)'s open
  question and the design question for (n3b) (decisions.md, 2026-10-22),
  before C4's Norm reaches it. Owner request of 2026-10-22, relayed by
  another session. Stopped 2026-10-22, inconclusive, at the budget of
  three batches of `docs/process/selecting-work.md`'s rule 1; revived
  2026-10-23 by the owner with six batches from its revival, for
  (u4b) to (u4d). Concluded 2026-10-23, with
  C4-SNe (`CartesianUniverses_SNe/`), C1b-SNe's fragment with one
  universe (`docs/experiments/cubical-universe-injectivity.md`): a
  model in which codes decode by evaluation gives the distinctness of
  type formers, and soundness by computability predicates stated at
  the normal type gives the injectivity of path types and of decodings
  up to judgmental equality, with no inversion of type equality and no
  argument over codes beyond the decoding of normal codes. The
  predicates lose a path type's syntactic line, which the fundamental
  lemma carries by recursion on the type (the experiment's note).
- **Swan's identity type in Cartesian cubical type theory.** Whether
  Swan's construction of identity types with judgmental J (arXiv
  1808.00915v1), which assumes cofibrations closed under finite union
  and containing both endpoint inclusions (p. 20), applies to the
  Cartesian interval and cofibrations of C1a, on a small fragment.
  Informs how C5's identity type is built: by Swan's construction if
  it applies, otherwise by another, before C5's Spec. It starts only
  after C4's Norm, Dec and Cons, as C5 does. Owner request of
  2026-10-23, relayed by another session. Angiuli et al. already adapt
  the construction to Cartesian cubes (MSCS 2021, §2.16, pp. 453–454),
  adding for that section four cofibration rules: interprovable
  cofibrations are equal, and three that close cofibrations under
  conjunction (its formation, introduction and elimination), which C1a's cofibrations lack. So the experiment starts
  from §2.16 and asks whether C1a's cofibrations can take those rules
  (decided 2026-10-23, decisions.md). Concluded 2026-11-07 on C1a-Conj
  (`docs/experiments/swan-identity.md`): C1a's cofibrations take the
  four rules, entailment stays decidable and complete for the cube
  model, so C5's identity type follows §2.16; whether C1a itself takes
  conjunction, and how C5 reads an element's cofibration, are C5's.
- **Lifting plainness from C2's Dec.** C2 decides equality only for
  plain terms, whose `if` motives have no Glue type (decisions.md,
  2026-10-23, option (c)); Sterling and Angiuli decide full judgmental
  equality for Π, Σ, path, Glue and the circle (arXiv 2101.11479v2,
  Corollary 47, as the request cites it). Question: can plainness be
  lifted in C2, by option (a) of that decision (`cteq` relates a Glue
  type's equivalences as full equivalences and reads a motive's Glue
  parts at the faces) or option (d) (compare `if` motives by the
  decision of type equality), the cheaper first, on a small system
  with C2's Bool, Glue and `if`, starting from the counterexample of
  the 2026-10-23 finding. If a route works, lifting plainness in C2 is
  planned, C3's (d7) and C4's (n4) are stated for all terms, and C3's
  Dec parts built on plainness are re-planned once; if neither works
  within budget, plainness is a documented boundary of the cubical
  branch, and C4's plan says what it means for codes of Glue types
  under `TEl`. Leaves out universes and codes (C4), the circle (C3) and
  the checker's fragment. Budget: six batches. It runs before C3's
  (d7) or C4's (n4) states anything, in C3's (d7) slot; until it
  finishes, C3's Dec continues only with parts that do not depend on
  plainness. It leaves C2's syntax question (annotating `glue` with
  its Glue type) with the owner. Owner request of 2026-10-23, relayed
  by another session.
  Done 2026-10-31 with C2-Plain (`CartesianGlue_Plain/`), by variant
  (a′) of option (a), within its budget: a readback that keeps a
  motive's Glue parts as systems over the faces is complete for the
  fragment; its soundness, the decision, Kan composition and Π, Σ and
  paths are untested, so lifting plainness in C2 is not yet planned
  (`docs/experiments/lifting-plainness.md`).
- **Soundness of (a′) on C2-Plain.** Whether (a′)'s readback, which
  keeps a Glue type's parts as systems over its faces, is sound on
  C2-Plain: every typed term and type related to its normal form.
  Informs whether lifting plainness in C2 goes on by (a′), to the
  clause of `com` at Glue types, or returns to option (d) or records
  plainness as a boundary. Leaves out Kan composition, Π, Σ, paths,
  universes and the circle, and the decision of equality. Budget: six
  batches, from 2026-11-01 (decisions.md, 2026-11-01). Done
  2026-11-01, within its budget (`docs/experiments/plainness-soundness.md`):
  sound, by a gluing relation whose fundamental lemma covers every `if`
  motive, Glue types included; lifting plainness in C2 goes on by (a′)
  to the clause of `com` at Glue types, and equality over (a′)'s
  normal forms is not yet decided.
- **Uniqueness of (a′)'s normal forms on C2-Plain.** Whether two terms,
  or two types, related to one normal form of (a′) on C2-Plain are
  judgmentally equal, where a normal Glue type relates its open terms
  in contexts extended by partial types equal only at its faces; with
  soundness and completeness, it decides C2-Plain's judgmental
  equality. Informs whether lifting plainness in C2 goes on by (a′) to
  the clause of `com` at Glue types or returns to option (d). Leaves
  out Kan composition, Π, Σ, paths, universes and the circle. Budget:
  four batches, from 2026-11-01 (decisions.md, 2026-11-01). Done
  2026-11-01, within its budget (`docs/experiments/plainness-uniqueness.md`):
  unique, Glue types included, so (a′) decides C2-Plain's judgmental
  equality of terms and of types with no plainness; lifting plainness
  in C2 goes on by (a′) to the clause of `com` at Glue types.
- **Reuse across the cubical rungs.** Which of three routes removes the
  copies of files that pass unchanged from one cubical rung to the next
  at the least cost: (b) an interface of module types in `LibCubical`
  with shared files as functors, (c) the same interface as a record
  passed explicitly, or (e) one source from which dune generates each rung's
  copy. Tried on `Equivalences.v` and `ComGlueLaws.v`, identical in C2
  to C5, on scratch copies outside the repository; the qualifying
  thresholds and the decision each outcome selects are part (p1) of
  `docs/plans/cubical-reuse.md`. Informs the owner's decision of
  2026-11-13 (decisions.md) on how the rungs share code. Leaves out
  files that use inversion or induction, normalization and
  near-copies. Done 2026-11-13 within its budget of four batches
  (`docs/experiments/cubical-reuse.md`): all three qualify on both
  files, with no file outside C5's own edited to take C5, and the
  outcomes select (b), with fewer lines than (c) (1431 against 1656,
  today 1434); (e) costs fewest lines but takes the files out of the
  source tree. The owner chose (b) for files identical across the
  rungs on 2026-11-13 (decisions.md).
- **Route (g) on C2 and C3.** Whether Product Lines of Theorems' recipe
  (features whose syntax and typing rules keep their recursion open, a
  new inductive type per rung, and proofs by induction as per-feature
  cases dispatched by a skeleton per rung) can build C2's and C3's
  `Syntax.v`, `SyntaxLaws.v`, `SubstLaws.v`, `Typing.v` and
  `Renaming.v`, so that adding the circle to C2 edits no base file, at
  no more cost than today's copies. On scratch copies outside the
  repository; the batches, measures and the decision each outcome
  selects are part (p1b) of `docs/plans/cubical-reuse.md`. Informs the
  owner's decision of 2026-11-13 (decisions.md) on how the rungs share
  code, for the files that prove by induction over the syntax or the
  derivations, which the experiment above left out. Leaves out
  normalization, universes, C4's and C5's formers, the other files
  that use `judg_mut`, and moving any rung. Budget: five batches.
  Done 2026-11-13 within its budget
  (`docs/experiments/cubical-reuse-route-g.md`): flat products (g2)
  build both rungs with today's statements, and adding the circle edits
  no base file, but by hand they cost 3% more lines for the syntax and
  8% more words for the judgments than the two copies, and the
  products' generated text, if committed, states the judgments twice.
  From a third product, generated in the build, (g2) costs less than a
  copy. Put to the owner (decisions.md, 2026-11-13).
- **Rows by layer.** Whether the rows of route (b), today one module
  type per shared file chained by `Include`, with fields moved down
  where the duplicate-name check requires, can be re-cut into a few
  rows by what their fields are (syntax and its substitutions,
  judgments, one row per type former), so that a newly converted file
  needs no new row, no later batch moves fields between rows, and a
  new rung adds a row for each new former instead of copying a chain.
  On scratch copies outside the repository: C4's and C5's rows re-cut
  for the files converted so far, everything built with no downstream
  file edited, then one further file converted on the new layout,
  counting the row edits it needed (the aim is none), with line counts
  beside the current layout. Informs the owner's choice of the rows'
  layout for the rest of (p3) of `docs/plans/cubical-reuse.md`
  (decisions.md, 2026-11-13). Leaves out C1b, normalization and the
  duplicate-name check's handling of included fields. No dedicated
  timing builds (owner request of 2026-11-13); a batch may note a time
  it sees. Budget: two batches. Concluded 2026-11-13 within its budget
  (`docs/experiments/rows-by-layer.md`): six layer rows build in C4
  and C5 with no downstream edit, saving 84 lines a rung, but
  `IdentityTyping.v` converted on them needed a new row and 12 fields
  moved down, against 8 on today's rows: the build order, not the cut,
  fixes where a row can go. Not adopted; (p3) goes on with the per-file
  rows.
- **Timing D5's deciders.** Whether D5's typing and conversion
  deciders run by `vm_compute` inside Rocq, and how their time grows
  with the size of closed terms; item 6 of the owner's decision of
  2026-11-16. Informs whether the deciders' design, recursion on a deep
  normalisation rebuilt in `Type`, stays before the features over D5
  build on it, or is restated with fuel-bounded functions. Leaves out
  extraction, terms of a real library and D4's axioms. Budget: six
  batches. Done 2026-11-16 in two batches
  (`docs/experiments/decider-timing.md`): as landed, no conversion
  ran, since the derivations came from opaque proofs; made
  transparent, with the recursions guarded by `Acc_intro_generator`,
  and with the step decider recursing on the head argument alone,
  typing is linear in the term and conversion linear in the steps at
  head redexes, quadratic for nested redexes and for substitution into
  large bodies, a cost of the small-step reduction. The design stays.
- **Inductive families on a small system.** Whether a schema of
  parameterized and indexed inductive families, with eliminators that
  compute on constructors, can be specified and proved on a small
  dependent language (Π, one universe), as (A) global declarations or
  (B) indexed W-types with families elaborated into them; item 8 of
  the owner's decision of 2026-11-16. Informs the schema and technique
  of D5's variant with inductive families. Leaves out universes beyond
  one, D5's other formers, neutral terms (its model is of closed
  terms), and mutual and nested families. Scratch files, no directory.
  Budget: six batches. Batch 1, 2026-11-16
  (`docs/experiments/inductive-families.md`): (A)'s specification,
  with the natural numbers, vectors, the identity family and W-types
  declared, typed, and one ι-step derived. Batch 2, 2026-11-16: (A)'s
  weakening and substitution of every judgment, by one induction for
  any class of substitutions; the schema's computed types commute with
  substitution given each declaration's scoping, at 200 lines, and its
  six cases of the induction take 62 of 248. Batch 3, 2026-11-16: the
  schema revised so that no argument type depends on a recursive
  argument, which makes the model definable family by family; the
  model of closed terms defined, in `Prop`, the family's case an
  inductive relation with its argument types' relations as premises,
  58 lines against Π's 7, checked on ℕ. Batch 4, 2026-11-16: the model
  revised to choose a type's case by closed weak-head reduction, one
  type with an untyped partial equivalence, since judgmental equality
  gives no injectivity before a model; every relation a partial
  equivalence and unique up to equivalence, by one induction, and
  closed under expansion; the family's part takes 188 of the proof's
  378 lines, Π's 16.
  Batch 5, 2026-11-16: the fundamental lemma, every rule outside the
  schema by a compatibility lemma (application gaining its domain's
  and codomain's well-formedness as premises), the schema's four cases
  as hypotheses, and from it canonicity by reduction and consistency;
  46 lines for the induction's 35 cases.
  Batch 6, 2026-11-16: the eliminator's case and its ι-rule by
  induction on the family's relation, given the motive's and branches'
  meanings. Stopped inconclusive at its budget: the four schema lemmas
  also need those meanings from the computed types and the family's
  meaning at related parameters (by induction on the signature), not
  done; (B) not probed. The owner chose (A) for D5's variant on
  2026-11-17, the two parts to be proved in it
  (`docs/plans/d5-families.md`).
- **Level variables for D5, by instantiation.** Whether judgments under
  constraints between level variables, defined as D5's (D5-Sig's for a
  signature) at every assignment meeting the constraints, give D5's
  variant with universe-polymorphic declarations, and at what cost:
  Stab, Safe and Norm at an instance, a sound checker, and what a
  decider needs beyond it; the owner's decision of 2026-11-17. Informs
  whether that variant is planned as a feature over D5-Sig by this
  route. Leaves out D5's formers but Π, ℕ, the universes and their
  codes, polymorphic inductive families and level inference. Scratch
  files, no directory. Ended 2026-11-17 in its six batches
  (`docs/experiments/level-variables.md`, "Verdict"): the route works.
  Stab, Safe and Norm follow from D5's and D5-Sig's at an instance with
  no lemma restated; a sound checker takes a sound entailment of
  constraints, by shortest paths with a maximum on the right decided
  by cases, types compared up to levels, and weak-head β-reduction of
  codes; a decider needs the entailment's completeness, open, which
  enters conversion at lifts of neutral codes. The variant D5-Lvl is
  planned over D5-Sig by this route (`docs/plans/d5-levels.md`).

- **Generic files on the D-ladder.** D3's and D5's
  `Validity/Introductions/Nat.v`, `Validity/Introductions/Empty.v` and
  `LogicalRelation/Introductions/Pi.v` as functors over module types
  stating each field once, per former, and their
  `Algorithmic/DeepNormalisation.v` by class dispatch over one
  eliminator per system, on scratch copies outside the repository.
  Informs the convention the owner adopts at part (p5) of
  `docs/plans/cubical-reuse.md`, from `LibLogRel`'s side. Two batches,
  in the refactoring slot, before (p5); its note goes under
  `docs/experiments/`, and no file under `theories/` changes (owner
  decision of 2026-11-19, item 7, `docs/process/decisions.md`, which
  lists its measures). Done 2026-11-19 in its two batches
  (`docs/experiments/generic-files-d-ladder.md`): the functors built
  with every importer unedited and every headline theorem closed, at
  1.8 times the copies' lines, with the rows new identical pairs and
  13 of `Pi.v`'s 22 fields owned by no former; class dispatch left
  `DeepNormalisation.v`'s eliminator, the same text in both systems,
  where it was.
- **Univalence in C5.** Whether `ua` and the contractibility of a
  universe's equivalences out of a code, the form of univalence D4 and
  D5 assume, are typed in C5 from its present rules, and at what cost;
  item 3 of the owner's decision of 2026-11-18. Informs the plan of
  D4's and D5's Cons by translation into C5: its univalence step costs
  C5 terms alone, or a rule C5 lacks. Leaves out the translation, the
  computation of transport along `ua`, and resizing. Budget: two
  batches. Done 2026-11-19 in its two batches
  (`docs/experiments/univalence-c5.md`): `ua` typed as a path in the
  universe, and Theorem 9's element, LibCubical's `wglue` with a path
  as its tube, typed on a scratch file, with no rule added. Verdict:
  the step costs C5 terms and their typing alone, about nine to ten
  batches, the inverse equivalences that D5's form (`A` on the left)
  needs and the passage to identity types priced from their statements
  rather than tried.

## Coherence defects

A defect is a notion stated twice within one system, a
cell whose state is wrong, or any other finding of a review
(`docs/process/reviewing.md`), recorded with the files involved, what
fixing it gains, what builds on it, and a fix sized to one batch. When two systems state the same notion
differently, that is not a defect: it is how variants compare
techniques.

- Rung lemmas restating LibCubical's (review of section 7 of
  2026-11-21). `LibCubical/NbeKanExt.v` (`47087513`, part (2b) of
  `docs/plans/cubical-reuse.md`) derives `cper_move` and
  `sat_later_iff` over the classes, and the rungs import it through
  their `NbeModelInstance.v`; yet C4's and C5's `NbeKanFill.v` still
  prove `cper_move`, and C5's `NbeKanIcomPrem.v` `sat_later_iff`, each
  above the instance, so each could be the library's lemma at the
  rung, as `NbeModelInstance.v` gives `ckan_at_ext`. C4's
  `sat_later_iff` is C1a's (`StageDecisions.v`), below the instance,
  and stays. The kind was found before: a rung restating a
  `LibCubical` lemma (`tm_subst_var_ren`, `55b3c5dd`). Fixing it
  gains each notion stated once in each rung. Builds on it: 21 files
  of C4 and 29 of C5 read `cper_move`, 18 of C5 `sat_later_iff`, by
  name, so a fix that keeps the names edits none of them; the report
  of part (2c) counts the trial's lines. Fix, small (three files,
  about 20 lines): each lemma replaced by
  `ltac:(nbe_at (@NbeKanExt.<name> ...))` at the rung's instances,
  under its name; and, as the kind recurs, a line in the plan's
  item 2 (`docs/plans/cubical-reuse.md`) saying that a pair moved
  into a library file leaves no rung lemma above the instance that
  the library file derives.
- A special case proved beside its general lemma (review of section 7
  of 2026-11-21). `CartesianTarget/UaIdSym.v`'s `id_sym_eq`,
  `id_sym`'s congruence at one end held fixed, is the case
  `a1' = a1` of `UaIdSymSym.v`'s `id_sym_cong`, and each is proved by
  J on its own (8 and 20 lines). The kind was found before (Session's
  `held_lt`, `5d1e1a22`). Fixing it gains `id_sym`'s congruence
  stated once. Builds on it: four uses of `id_sym_eq` in
  `UaIdSymSym.v` and `UaPathRid.v`, and parts (t5c) and (t5d) of
  `docs/plans/d4-d5-cons.md`, which read `id_sym` through its
  congruence. Fix, small (two files, about 40 lines moved):
  `trefl_eq` and `id_sym_cong` move into `UaIdSym.v`, and
  `id_sym_eq` is proved from `id_sym_cong` at `E_refl`; and, as the
  kind recurs, a line in `docs/process/writing-workflow.md` asking a
  new congruence lemma at more arguments to replace the one at fewer.
