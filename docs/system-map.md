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

**Notes.** A row's notes, under its section's table, say only what the
map alone can say: the row's route and source, and how it departs from
the source; what a `partial` covers, or what an `absent` waits on;
decisions, one line each, with the date, who decided, and where the
reasoning lives; and open questions. They list no lemmas or files and
do not explain proofs: the audit files hold the headline theorems, and
each file's header explains that file. Each row's notes stay within
about 15 lines. (Owner request of 2026-10-20.)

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
| System F (Church-style, `SystemF/`) | present | present | present | present (weak, CBV, Girard) | present (consistency, canonicity) | n/a | present |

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
| NumFuzz-style rounding-error types (`NumFuzz/`) | present | present (weakening, substitution of values) | present (preservation, progress, determinism) | present (weak, CBV, Tait) | n/a | present (error soundness, binary logical relation) | absent |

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
  and order.
- Fuzz is the terminating core of Reed and Pierce's calculus: numbers,
  `⊸`, `⊗` and `!s`, without recursive types, sums or general
  recursion, so its metric relation needs no step indexing.
  Sensitivities are the nonnegative rationals with infinity, on the
  standard library's `Qc`, since its reals rest on axioms; they are an
  instance of Graded's semiring record, shared in `LibGrades`. Its
  Norm and Dec are Graded's, with the order reversed in the checker.
- NumFuzz follows Kellison and Hsu (arXiv 2405.04612v2): Fuzz's types
  with unit, sums, a cartesian product and a monad `M u` graded by
  rounding error, over let-normal terms. The numbers, the operations
  and the rounding function are parameters, as in the paper, so the
  headline theorems stay closed without Flocq (owner decision,
  backlog, 2026-10-19). Its Bound is the paper's error soundness
  (Corollary 4.20, p. 22), by a binary logical relation between the
  ideal and the rounded run instead of the paper's metric semantics,
  over a metric on numbers given as a relation with its laws. A
  concrete rounding model can be its own row later.
- NumFuzz's typing is one judgment over types and a sensitivity
  vector, not Fuzz's two, since the error bound of a sequence depends
  on a sensitivity; its reduction always rounds, with a given function
  (decided 2026-10-20 by the batch that wrote its Spec; the reasons and
  the departures from the paper are in its `Typing.v` header). A
  sequence binds any term and runs it in place, without Fig. 3's
  reassociation, so that a reduction of its computation is one of the
  sequence (decided 2026-10-20 by the batch that wrote Safe).
- NumFuzz's Dec waits on an owner decision (backlog, 2026-10-20): a
  complete checker needs annotations the syntax lacks.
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
| Binary session types, classical processes (`Session/`) | present | present | present (preservation, communication safety) | present (top-level cut elimination, hereditary predicate) | present (no closed process) | present (deadlock freedom) | present (split by free channels) |

Notes. Bound is deadlock freedom. This section starts with the binary
case because the multiparty theory is harder to get right: Scalas and
Yoshida report flaws in the classic multiparty safety proofs, and
Tirore, Bengtson and Carbone mechanize subject reduction for a revised
theory (`literature.md`).

- The row follows Wadler's classical processes: session types are the
  multiplicative and additive propositions of classical linear logic,
  and processes are typed by one-sided sequents. Forwarding, the
  exponentials and the quantifiers are left out. Contexts are total
  functions from channels to optional types, so one renaming lemma
  covers the weakenings, strengthenings and exchanges that reduction
  performs. Reduction is top-level cut reduction.
- Its Safe is preservation and communication safety, and its Bound is
  deadlock freedom, about open processes, since its Cons is that no
  process is typed in the empty context, by the two-valued model of
  linear logic. Its Norm is Wadler's top-level cut elimination, whose
  proof Wadler sketches; the induction written here is for a
  hereditary predicate with heights.
- Its Dec splits a context by the channels that occur on each side,
  the only split that can succeed, where Linear's checker passes
  leftover variables on.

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
| D5. The target: D4 with unit, booleans and binary sums (`MLTTTarget/`) | present | partial (weakening) | absent | absent | absent | n/a | absent |
| D2-W. Variant of D2 with weak J (`MLTTSigmaId_WeakJ/`) | present | present | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, by translation into D2) | n/a | present (decision procedures) |

Notes.
- LogRel-Coq already proves these properties for a theory close to D1
  and D2, and adapting it is the expected route (`vision.md`). In D1 and
  D2, Safe means subject reduction, derived from the logical relation
  as LogRel-Coq derives it.
- D1 is adapted from LogRel-Coq at commit `9ca549d`, with Σ and
  identity types removed (`MLTT/`, ledger file `MLTT.md`); its headline
  theorems are in the sections MLTT (D1) of `audit/Dependent.v` and
  `audit/DependentDec.v`, and each file's header gives its subject and
  how it departs from upstream. The route is upstream's: the
  fundamental lemma of a logical relation over a generic typing
  interface, at several instances, gives Stab's substitution half,
  Safe, Norm, Cons and completeness of algorithmic conversion and
  typing, and so deep normalisation. Progress is not stated apart from
  subject reduction, since it is weak-head normalisation.
- D1 departs from LogRel-Coq in canonicity, by induction on
  reducibility at `tNat` rather than from deep normalisation, and in
  its checker: decision procedures into a sum type, by recursion on
  the derivations of upstream's termination proof, not functions in a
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
- Its logical relation is McTT's model (owner decision, backlog,
  2026-10-19; experiment "Predicative hierarchy for D3's relation"):
  in `Prop`, by recursion on the level, over LogRel-Coq's cases, so its
  results are `inhabited` statements. It departs from D2 also in
  substitution, by induction on derivations (decided 2026-10-19), and
  in soundness of algorithmic conversion, by uniqueness of types.
- Its Dec decides the declarative judgments in `inhabited`, under
  `inhabited` preconditions; the intermediate tag's typing and
  reductions are `inhabited` too (decided 2026-10-20 by the batch that
  made that tag an instance).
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
  `absent`: D3's is about the empty context, and
  consistency with univalence needs a model, which nobody has
  formalized here.
- D5 is D3 restated in `MLTTTarget/` (ledger file `MLTTTarget.md`) with
  unit (with η, no eliminator), booleans and binary sums, each with a
  code in every universe, over D4's context of axioms restated over
  D5's terms (formers decided 2026-10-19 by the batch that wrote them).
  Its headline theorems are in the section MLTTTarget (D5) of
  `audit/Dependent.v`.
- D5's Stab is `partial`: stability under weakening is proved, and
  stability under substitution can follow D3's proof by induction on
  derivations. Its Safe, Norm, Cons and Dec wait on it.
- Whether judgmental J is conservative over weak J, in a theory with
  univalence, is a research question: no development found so far
  proves it. D2 and D2-W are where a comparison can start.

## 7. Cubical type theory

A branch beside the ladder, added by the owner's decision of
2026-10-19 (backlog): homotopy type theory in which univalence computes
and higher inductive types exist, in Cartesian rather than De Morgan
cubical type theory, because the only normalization proof found is for
the Cartesian theory. Each row is split into sub-nodes before work on
it starts. The rows are written here, following the papers below; no
upstream code is expected, so no license gate applies unless a later
batch adapts code.

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| C1a. The Cartesian interval and its cofibrations: dimension terms, cofibrations closed under equality, disjunction and ∀, and entailment (`CartesianInterval/`) | present | present (weakening, dimension substitution, cut) | n/a | n/a | n/a | n/a | present (decision of entailment) |
| C1b. C1a with path types, coercion and homogeneous composition, over booleans (`CartesianPaths/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution, entailed equality of dimensions) | present (subject reduction, determinism) | present (every term equal to a normal form, under cofibration hypotheses to a normal tree; every type to a normal one on each face; stabilized neutrals, pointwise) | present (consistency, by a model over two points; canonicity) | n/a | absent |
| C1b-SNe. Variant of C1b's fragment without Kan composition or cofibrations, normalized with stabilized neutrals (`CartesianPaths_SNe/`) | present | present (dimension substitution, renaming) | absent | present (every term and type equal to a normal form; stabilized neutrals, pointwise) | absent | n/a | partial (decision of equality of terms and of types, by evaluation) |
| C1c. C1b with Π and Σ: the whole of C1, Cartesian cubical type theory without universes | absent | absent | absent | absent | absent | n/a | absent |
| C2. C1 with Glue types, so that univalence holds as a theorem | absent | absent | absent | absent | absent | n/a | absent |
| C3. C2 with the circle, the first higher inductive type | absent | absent | absent | absent | absent | n/a | absent |
| C4. C3 with a cumulative hierarchy of Tarski universes with lifts, as in D3, built the McTT way | absent | absent | absent | absent | absent | n/a | absent |

- The branch does not depend on D3. D3's startable cells come before
  it, but it does not wait for all of D3; then its rows come before
  D4's and D5's (`docs/process/selecting-work.md`). The first cells are C1's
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
- C1b follows the same paper (§§2.4–2.7, 2.10, 2.13), ledger file
  `CartesianPaths.md`, with a primitive heterogeneous composition
  `com` of which coercion and homogeneous composition are instances,
  as in the paper. Its booleans take the paper's second option, after
  Cohen et al., so that equality can be decidable: composition in
  `bool` computes only on constant `true` and `false` (decided
  2026-10-20 by the batch that wrote its Spec). Types have no systems
  and no `abort`, which no type former of C1b needs.
- C1b's Safe is for Huber's typed, deterministic weak-head reduction
  (arXiv 1607.04156v2, §2), adapted to Cartesian `com` and C1b's
  booleans.
- C1b's Cons: consistency, from a model that reads the interval as
  the two points 0 and 1, where path types are singletons; canonicity,
  by Huber's argument, for terms without cofibrations or variables of
  terms in any dimensions. The model cannot show that `bool` has no
  path from `true` to `false`; canonicity does (Huber's Corollary
  4.22).
- C1b's canonicity is judgmental, as Huber's Corollary 4.21 is: its
  predicates read `bool` up to judgmental equality, not reduction
  (decided 2026-10-20 by the batch that wrote them; the reason is in
  `Computability.v`'s header).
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
- C1b's Norm: a term under cofibration hypotheses equals under them a
  normal tree, nested systems over the disjunctions of the hypotheses'
  normal forms, each leaf normalized at the unifier of its face (after
  Huber's Remark 4.18, arXiv 1607.04156v2, p. 23); types have no
  systems, so a type has a normal form on each face. A stuck `com` at
  `bool` is neutral, its tube a system of normal forms, one per
  equation of its cofibration. Uniqueness of normal forms is not
  proved, and C1b's Dec waits on it.
- C1b's Dec takes the route of the experiment "Decision of equality
  for cubical normalization" below: normalization by evaluation, a
  stuck composition read at the canonical faces of its cofibration.
  Completeness is proved without hypotheses, from a model of the
  judgments under hypotheses whose values are natural. Soundness is
  not written, so Dec stays absent; it goes by a gluing model (Hu,
  Jang and Pientka, JFP 2023, §7), not by C1b-SNe's idempotence on
  Tait normal forms (decided 2026-10-20 by the batch that wrote
  `Gluing.v`; the reason is in its header).
- C1b-SNe is that experiment's variant (ledger file
  `CartesianPaths_SNe.md`): C1b's syntax, with its own judgments for
  booleans with a non-dependent `if` and path types, without
  cofibrations; its headline theorems are in `audit/Cubical.v`.
- C1b-SNe's Dec is partial: equality of terms and of types is decided
  by normalization by evaluation (the experiment "Decision of equality
  for cubical normalization" below); a type checker is not written.
- C2 states univalence without universes, as Sterling and Angiuli do.
  C4's universes are Tarski with lifts, as D3's, and Prop-valued in the
  proof, as decided for D3 (backlog, 2026-10-19).
- Later candidate: Swan's identity type (arXiv 1808.00915), so that J
  computes judgmentally, and a translation of D4 into C4 that reads
  D4's univalence variable as C4's theorem. Swan's general construction
  assumes that cofibrations are closed under finite union and contain
  both endpoint inclusions, not that they are closed under composition
  (arXiv 1808.00915v1, p. 20); whether it applies to Cartesian cubical
  sets is to be checked. Cohen, Coquand, Huber and Mörtberg (arXiv 1611.02108) treat
  the De Morgan theory.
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

## Experiments

Each experiment compares techniques by building variants of one
system, each in its own directory, and is written up in
`docs/experiments/`. Each line below names the comparison and the
decision it informs. An experiment that informs an upcoming decision
runs before the work that depends on it
(`docs/process/selecting-work.md`).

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
  logical relation under the owner decision of 2026-10-19 (backlog),
  before D3's Stab. Done 2026-10-19
  (`docs/experiments/predicative-hierarchy.md`): the first three fail
  at the universe case with universe inconsistencies, the staged codes
  get past it but need a fundamental lemma that bounds stages by
  limits over small types, which was not attempted, so D3's relation
  stays blocked on the owner. Settled by the owner the same day
  (backlog): D3 takes McTT's model, with `Prop`'s impredicativity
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

## Coherence defects

A defect is a notion stated twice within one system, a
cell whose state is wrong, or any other finding of a review
(`docs/process/reviewing.md`), recorded with the files involved, what
fixing it gains, what builds on it, and a fix sized to one batch. When two systems state the same notion
differently, that is not a defect: it is how variants compare
techniques.

- C1b and C1b-SNe state the same laws of C1b's syntax twice:
  `CartesianPaths_SNe/DimLaws.v` restates, with the same statements,
  nine lemmas of `CartesianPaths/DimLaws.v` (substitution of dimensions
  in terms, types and contexts) and six of `CartesianPaths/Computability.v`
  (the size of types, its induction principle and `dup_dscons`), and
  `CartesianPaths_SNe/Stability.v` and `Inversion.v` restate lemmas of
  `CartesianPaths/Induction.v`, `DimStability.v` and `Renaming.v` on
  contexts and renamings. The variant already imports C1b's syntax
  (`SyntaxLaws.v`). Fixing it leaves one copy of each law for C1c,
  which extends C1b's syntax with Π and Σ and must extend these laws
  once. Fix: move the lemmas of C1b's files that mention no judgment
  into a syntax-level file of `CartesianPaths/` that both systems
  import, and drop the variant's copies; lemmas whose statements are
  the same text but mention each system's own judgments stay.
- C1b's domain for normalization by evaluation is C1b-SNe's, stated
  again: the readings, their equality and stages, values and their
  shifts (`CartesianPaths/Domain.v`, lines 29–116) are the first part of
  `CartesianPaths_SNe/Evaluation.v`, word for word but for the names
  `tval`/`sty` and `econs`/`vcons`, and about thirty lemmas of the two
  `ReadingLaws.v` files are the same, as are `shape` and `shape_of`
  in the two `NormalForms.v`. Fixing it lets C1b's Dec soundness and
  C1c's evaluation extend one domain. Fix: move the readings, stages,
  values and shapes, with their laws, into files of `CartesianPaths/`
  that depend only on the syntax, have C1b-SNe import them (choosing
  one of each pair of names), and keep in each system only its own
  evaluation, readback and their laws.
- C1b's notes in section 7 run to about 34 lines, over the map's
  "Notes" limit of about 15, and explain proofs (how a normal tree is
  built, what the Dec route proves without hypotheses). Fixing it keeps
  the map readable as C1c and C2 add their own notes. Fix: cut the
  notes on C1b's Safe, Cons, Norm and Dec to route, source, departure
  and dated decisions, one line each, moving any reasoning not already
  in a file header into the header of the file the decision names.
- Two files of section 7 are over the line guideline and split by
  subject: `CartesianInterval/Normal.v` (263 lines; its last section,
  from line 150, proves the normal form interderivable with the
  cofibration) and `CartesianPaths_SNe/EvalLaws.v` (263 lines; its
  laws of substitution of dimensions and renaming, from line 185, are
  the subject C1b keeps apart in `EvalSubst.v`). Fixing it keeps the
  two systems' files matching for the deduplication above. Fix: split
  each at the named section, with ledger rows, and update module paths
  in `audit/Cubical.v`.
