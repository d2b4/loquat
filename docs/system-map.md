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
about 15 lines. (Owner request of 2026-10-20; the notes of D2 and later
rows are trimmed to this rule one system per batch, as the backlog
records.)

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
- STLC also proves that call-by-value reduction is deterministic and
  that types are unique. Its Dec is a function that synthesizes a type
  and checks it, proved sound and complete (`Checker.v`). Its Cons is
  canonicity for booleans, with abstractions as the canonical forms at
  function type.
- Every SystemT term synthesizes its type: the recursor `nrec z s n`
  takes its step function as a term of type `TArr TNat (TArr A A)`, and
  each injection carries the type of the other summand. So its Dec is
  a synthesizing checker like STLC's (`Checker.v`), and types are
  unique.
- SystemT's Norm extends STLC's Tait relation: at product and sum type
  the relation names the value a term reduces to, and the recursor case
  is an induction on the numeral. Reduction is deterministic
  (`Determinism.v`). Its Cons is canonicity for natural numbers: each
  closed term of type `TNat` evaluates to exactly one numeral.
- `STLC_Intrinsic` is STLC with terms indexed by their context and
  type, for the intrinsically typed syntax experiment. It has no
  typing judgment, so renaming and substitution preserve types by
  their own types, and so does reduction. Variables are typed by a
  function on the context rather than an inductive family, so that
  renaming and substitution need no dependent pattern matching. Its
  Norm and Cons follow STLC's proofs step for step; the logical
  relation needs no typing conjunct and closed substitutions need no
  closedness condition, but inverting a reduction leaves equalities of
  dependent pairs, removed with the decidable equality of types. Its
  Dec is an elaborator from untyped terms with annotations into typed
  terms (`Checker.v`).
- `STLC_Scoped` is STLC with terms indexed by their scope, `tm n` for
  terms with at most `n` free variables, for the binder representation
  experiment. Variables are the elements of `fin n`, defined by
  recursion on `n` like `STLC_Intrinsic`'s variables, and a context is
  a function from them to types, so every variable has a type and
  reduction is defined on closed terms only. The scope is a
  non-uniform parameter of the term and typing types, so inverting a
  derivation needs no equalities between scopes; progress is an
  induction on the closed term, since `fin 0` is empty. Its Norm and
  Cons follow STLC's proofs step for step. A closing substitution has
  type `fin n -> tm 0`, so `R_subst` and `subst1_up` need no
  closedness condition, and the closing substitution of a closed term
  is the identity `var`; the relation keeps its typing conjunct, since
  typing is still a separate judgment. Its Dec is STLC's synthesizing
  checker (`Checker.v`), whose variable case cannot fail.
- `STLC_NbE` is STLC with the same syntax, typing and call-by-value
  reduction, for the normalization technique experiment. It extends
  STLC, importing its syntax, typing, substitution and safety files,
  so its Stab for typing and its Safe are STLC's theorems. Its Spec adds
  a typed βη-conversion judgment, with η for functions and none for
  booleans (`Conversion.v`), which is what normalization by evaluation
  decides; its Stab covers conversion as well as typing
  (`ConvStability.v`), and a call-by-value step of a typed term is a
  conversion (`step_conv`). Its Norm computes the η-long β-normal
  form of every typed open term by evaluation into a semantic domain
  and readback, and proves the term convertible to it
  (`Normalization.v`). Normal and neutral forms are a syntax of their
  own, with a typing judgment that admits a neutral only at `TBool`, so
  normal forms are β-normal by construction and η-long by typing
  (`Normal.v`). The domain is a Kripke model: a function value takes a
  renaming into a larger context before its argument, and a boolean
  value is `true`, `false` or a neutral, so a conditional on a neutral
  is reflected (`Semantics.v`). Evaluation recurses on a copy of the
  typing judgment in `Type`, since a `Prop` derivation cannot be
  eliminated into the domain; every typing derivation has such a copy
  (`typed_der`). Soundness is the fundamental lemma of a Kripke
  relation between terms and values, closed under renaming and
  conversion, which reflection and reification preserve
  (`LogicalRelation.v`). The relation needs no reduction, so Norm is
  stated for conversion rather than call-by-value evaluation; that
  normal forms are unique, which would decide conversion, is not yet
  proved.
- `STLC_NbE`'s Cons is canonicity for conversion, read off the normal
  forms: no neutral is typed in the empty context, so a closed boolean
  converts to `tru` or `fls` and a closed function to an abstraction
  with a normal body (`Canonicity.v`). It needs no logical relation of
  its own, where STLC's canonicity uses evaluation. That `tru` and
  `fls` are not convertible, which makes the disjunction exclusive,
  waits for uniqueness of normal forms.
- `STLC_NbE`'s Dec is STLC's synthesizing checker, except that
  synthesis returns the `Type`-valued derivation with the type
  (`Checker.v`). Evaluation needs that derivation, so with the checker
  normalization by evaluation is a function on terms, `norm`, proved to
  return a normal form the term converts to (`norm_correct`).

## 2. Polymorphism

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| System F (Church-style, `SystemF/`) | present | present | present | present (weak, CBV, Girard) | present (consistency, canonicity) | n/a | present |

Notes.
- SystemF uses de Bruijn indices for type and term variables. Its
  context lists only the types of term variables and is shifted under
  a type abstraction, and types need no well-formedness judgment. Its
  Stab includes stability under type substitution, which preservation
  needs for type application.
- SystemF's Norm uses Girard's reducibility candidates, the first
  logical relation in the map that quantifies over relations. In its
  call-by-value form a candidate is any set of terms, each type denotes
  a set of closed values, and a term is related when it evaluates to a
  related value, so candidates need no closure conditions. It is also
  the first relation in the map split into value and expression parts.
  The fundamental lemma substitutes for both sorts of variable; the
  type substitution only rewrites annotations.
- SystemF's Cons comes from the same relation by choosing a candidate:
  the empty one shows that no closed term has type `∀X. X`, and the
  set of two arguments shows that a closed Church boolean selects one
  of them (`Consistency.v`).
- SystemF's Dec is a checker like STLC's (`Checker.v`), since the
  terms carry their types. Without those annotations, in Curry style, type checking
  is undecidable (Wells 1999).

## 3. Substructural and graded systems

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Linear λ-calculus (multiplicative, `Linear/`) | present | present | present (closed terms) | present (CBV, size decrease) | n/a | present (usage, step bound) | present |
| Graded λ-calculus over a semiring of grades (`Graded/`) | present | present | present | present (weak, CBV, Tait) | n/a | present (usage preserved by reduction) | present (usage inference) |
| Fuzz-style sensitivity types (`Fuzz/`) | present | present | present | present (weak, CBV, Tait) | n/a | present (metric preservation) | present (sensitivity inference) |
| NumFuzz-style rounding-error types | absent | absent | absent | absent | n/a | absent | absent |

Notes.
- Linear has ⊸, ⊗ and 1. Its contexts give each de Bruijn index a type
  when the variable is available and `None` when it is not, so the
  contexts of a derivation share one length and split pointwise. Stab
  is weakening and strengthening by an unused variable and substitution
  for a variable used once, each at any index. Safe is for closed
  terms, as call-by-value evaluation needs.
- Linear's Bound has two parts: a typed term uses each available
  variable exactly once and no other (`usage`), and each step shrinks
  a closed term, so no reduction sequence is longer than the term's
  size (`steps_bound`). Its Norm follows from the second part with no
  logical relation. Its Dec passes the variables a subterm leaves
  unused on to the next subterm, so it never guesses a split
  (`Checker.v`).
- Bound is the resource property. For the linear and graded calculi,
  each variable is used as its grade says. For Fuzz, functions are as
  sensitive as their types say (metric preservation). For NumFuzz,
  floating-point results lie within the typed error of the exact ones.
- The graded calculus takes the grade semiring as a parameter, so the
  linear, affine and counting systems are instances of one proof
  (`Graded/Semiring.v` defines all three). It has graded functions and
  a graded box. Typing checks types only; a separate usage judgment
  over grade vectors, as in `graded-type-theory`, says how each
  variable is used. Vectors are functions from indices, so they have
  no length. Its Bound is that reduction of a well-typed term
  preserves its usage (`Bound.v`), from usage weakening and a usage
  substitution lemma that scales the substituted term's usage by the
  grade of the variable it replaces (`UsageSubst.v`). The proof uses
  only the semiring laws, so multiplication need not commute. Typing
  is needed only to match the grade of an application with that of
  the abstraction it applies; `Bound.v` has a counterexample without
  it.
- Graded's Dec decides typing and usage together, for any semiring
  with decidable equality and order (`UsageInference.v`,
  `Checker.v`); the three instances have both. Instead of guessing grade vectors, it infers the vector a
  term uses, with a side condition at each binder, as
  `graded-type-theory` does: a term is well-used at a vector exactly
  when its side conditions hold and the vector is below the inferred
  one. The given vector is a list of grades, one per variable of the
  context, so that the comparison is finite.
- Fuzz is the terminating core of Reed and Pierce's calculus: numbers,
  1-sensitive functions `⊸`, the tensor `⊗` and the scaling modality
  `!s`, with rational constants and addition, and without recursive
  types, sums or general recursion. Sensitivities are the nonnegative
  rationals with infinity, built on the standard library's canonical
  rationals `Qc` because its reals rest on axioms; zero times infinity
  is zero (`Grade.v`). They are an instance of Graded's semiring
  record, which with the grade vectors lives in the library
  `LibGrades` (`Sensitivity.v`). As in Graded, typing checks types only and a
  separate judgment over vectors gives the sensitivity to each
  variable (`Sensitivity.v`). Its Norm is Graded's Tait proof with a
  case for the tensor, whose eliminator binds two variables. Its Bound
  is metric preservation (`Bound.v`): closed by two substitutions
  whose values lie at given distances, a well-typed term evaluates to
  values at most the sensitivity-weighted sum of those distances apart.
  The binary relation (`Relation.v`) is defined by recursion on types;
  with no recursion in the language it needs no step indexing.
  `sensitivity_num` is the special case of one numeric input.
- Fuzz's Dec is Graded's checker (`SensInference.v`, `Checker.v`),
  with the order reversed: a term may always be counted as more
  sensitive, so the checker infers the least sensitivity vector a term
  allows and checks that the given one is above it. Sensitivities have
  decidable equality and order, so no hypothesis is needed.
- The NumFuzz row models rounding abstractly, without Flocq (owner
  decision, backlog, 2026-10-19): an ordered field and a rounding
  function with a relative-error bound are hypotheses, so the headline
  theorems stay closed. A concrete rounding model can be its own row
  later.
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
- Cost has booleans, functions and a monad graded by cost: `TM n A`
  holds computations that return an `A` after counting at most `n`
  steps, written with `ret`, `bind` and `tick`, and a computation's
  bound may be weakened. Pure reduction is call-by-value and free; a
  separate execution relation runs computations, labelling each step
  with the steps it counts, one for a `tick`. Its Bound is that
  executing a computation of type `TM n A` counts at most `n` steps
  (`cost_bound`), from preservation with the bound reduced by the
  count. Its Norm needs a logical relation because pure β-reduction is
  free: at computation type the relation asks that execution return a
  related value, so a closed computation of type `TM n A` returns a
  value after counting at most `n` steps (`exec_normalization`).
- Cost's Cons is canonicity, from normalization and the canonical-forms
  lemma as in STLC: a closed term of type `TBool` reduces to `tru` or
  `fls` (`canonicity`), and executing a closed computation of type
  `TM n TBool` returns one of them after counting at most `n` steps
  (`exec_canonicity`).
- Cost's Dec: `T_sub` makes types not unique, at grades nested inside
  a type as well as at the top, so the checker synthesizes a pattern,
  a type whose grades are exact or bounded below, standing for all the
  types of a term (`infer_sound`, `infer_complete`); the branches of
  `ite` meet by intersecting patterns, and an argument must match its
  function's annotated domain (`check_correct`, `has_type_dec`). Since
  2026-10-20 `bind A t u` carries the type `A` of the value it binds,
  as AARA's binders do: different bodies need different grades inside
  `A`, so without the annotation a checker would solve constraints
  between grades.
- The second row follows the type system of Hoffmann, Aehlig and
  Hofmann, which attaches potentials to types.
- AARA is first-order, after Hofmann and Jost: booleans, pairs and
  lists whose type carries a potential per element, calls to a
  signature of recursive functions, and `tick` for cost. A judgment
  bounds the cost of a term by a number plus the potential of its
  context; contexts split by sharing each variable's potential, a
  list cell pays its potential when built and returns it when
  matched. Reduction substitutes closed values, which are typed at a
  cost equal to their potential, so Stab is weakening at the end of
  the context (`typing_app`) and substitution of a closed value at
  any index (`typing_subst`), and soundness is proved syntactically:
  each step's cost is paid by the bound (`preservation`), and every
  reduction sequence costs at most the bound (`cost_bound`). With
  general recursion programs may diverge, so Norm is n/a; the bound
  covers every finite prefix of a run. For Dec, `letin`, `matchp` and
  `matchl` carry the type, with its potentials, of the term they bind
  or take apart; checking against a given bound then searches the
  finitely many sharings of the context and divisions of the bound
  (`check_correct`, `has_type_dec`). Inferring the potentials by
  linear programming, as the papers do, is not attempted.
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
  with `One`, `Bot`, `Tensor`, `Par`, `Plus` and `With`, and processes
  are typed by one-sided sequents. Forwarding, the exponentials and the
  quantifiers are left out. Contexts are total functions from channels
  to optional types, so one renaming lemma covers the weakenings,
  strengthenings and exchanges that reduction performs
  (`typing_ren`). Reduction is top-level cut reduction: principal
  reductions, commuting conversions, and a symmetry rule. Safe is
  preservation (`preservation`) and communication safety: when both
  sides of a cut act on its channel, the actions are dual and the cut
  reduces (`comm_safe`).
- Session's Bound is deadlock freedom (`Progress.v`): every well-typed
  cut reduces (`progress`), by a principal reduction when both sides
  act on its channel and otherwise by a commuting conversion or a
  reduction inside one side; with preservation, a process reached by
  reduction reduces again or acts on an endpoint it holds
  (`deadlock_freedom`). The statement is about open processes, since
  none is typed in the empty context (Cons).
- Session's Cons is the consistency of the logic: no process is typed
  in the empty context (`no_closed`, `Progress.v`), so the empty
  sequent has no proof. The two-valued model of linear logic, with
  duality as negation, makes some held endpoint of a well-typed
  process true.
- Session's Norm is Wadler's top-level cut elimination: every
  well-typed process reduces to one that is not a cut
  (`Normalization.v`, `top_cut_elim`). It is proved for a hereditary
  predicate, a process reducing to an action whose continuations
  satisfy it at a lower height (`Hereditary.v`, `hn`). Commuting
  conversions rename continuations, so renaming must keep the
  predicate and its height (`hn_ren`), which needs renaming to commute
  with the reduction of well-typed processes (`RenamingSteps.v`,
  `step_ren`); typing supplies the side condition, implicit in the
  rule, that a closed channel is not used after `wait`. A cut of two
  processes with the predicate has it (`cut_HN`), by induction on the
  size of the cut type, for principal reductions, and then on the sum
  of the heights, for commuting conversions; the rule `S_sym` is
  handled by the same cases for the mirror image. Every well-typed
  process then has it, by induction on typing (`typed_HN`).
- Session's Dec is a checker for contexts whose endpoints lie below a
  given bound (`Checker.v`); the bound makes the emptiness test at
  `close` finite. Since a well-typed process uses exactly the
  endpoints it holds (`occurs_iff`), the checker splits the context at
  a `send` or a cut by the channels that occur on each side, the only
  split that can succeed, where Linear's checker passes leftover
  variables on. Types need no equality test: each action's type is
  read from the context, and a cut carries its own.

## 6. Dependent types, toward the target

Each rung adds to the one before; the last row is a variant of D2,
not a rung. The equality judgment is typed and includes η from the
first rung on (`vision.md`).

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| D1. MLTT core: Π with η, one universe, natural numbers, empty type (`MLTT/`) | present | present | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, canonicity) | n/a | present (decision procedures) |
| D2. D1 with Σ (with η) and identity types with judgmental J (`MLTTSigmaId/`) | present | present | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, canonicity) | n/a | present (decision procedures) |
| D3. D2 with a countable, cumulative hierarchy of Tarski universes with lifts (`MLTTUniverses/`) | present | present (weakening; substitution, by induction on derivations) | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, canonicity) | n/a | present (decision procedures) |
| D4. D3 with univalence and resizing as context variables (`MLTTUnivalence/`) | present | present (D3's, applied in D4's contexts) | present (subject reduction, D3's) | present (weak-head, D3's) | absent | n/a | absent |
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
  in `Prop`, by recursion on the level, over LogRel-Coq's cases. Its
  results are so `inhabited` statements, and derivations in `Type` are
  computed by decisions. It departs from D2 also in substitution, by
  induction on derivations (decided 2026-10-19), and in soundness of
  algorithmic conversion, by uniqueness of types.
- Its Dec decides conversion and typing; the declarative decisions,
  and the preconditions on contexts and types, are of `inhabited`
  judgments. Completeness of
  conversion is the fundamental lemma at the intermediate tag, and
  completeness of typing an induction on declarative derivations, both
  in `inhabited`. That tag's
  typing and reductions are `inhabited`, since D3's soundness is
  (decided 2026-10-20 by the batch that made it an instance). Deep
  normalisation is then computed in `Type` by recursion on the
  accessibility of a relation read off derivation heights, so the
  checker can recurse on it as D2's does.
- D4 is D3's judgments over a context that begins with univalence and
  propositional resizing for each level up to a bound, as closed types
  of D3 assumed as variables (decided 2026-10-19 by the batch that
  wrote them; ledger file `MLTTUnivalence.md`). Univalence is stated as
  the contractibility of the type of equivalences out of a code, after
  the HoTT book's Theorem 5.8.4. Its headline theorems are in the
  section MLTTUnivalence (D4) of `audit/Dependent.v`.
- D4's Stab, Safe and Norm are D3's theorems applied in D4's contexts,
  where the axioms stay variables of their types; a term can be stuck
  on an axiom, as the centre of univalence is. Dec carries over from
  D3 once D3 has it, since assumptions in the context do not change
  those proofs. Cons is `absent`: D3's is about the empty context, and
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
| C1b. C1a with path types, coercion and homogeneous composition, over booleans (`CartesianPaths/`) | present | present (cofibration weakening and cut, dimension substitution, renaming, substitution, entailed equality of dimensions) | present (subject reduction, determinism) | partial (every term and type judged without cofibration hypotheses equal to a normal form; stabilized neutrals, pointwise) | present (consistency, by a model over two points; canonicity) | n/a | absent |
| C1b-SNe. Variant of C1b's fragment without Kan composition or cofibrations, normalized with stabilized neutrals (`CartesianPaths_SNe/`) | present | present (dimension substitution, renaming) | absent | present (every term and type equal to a normal form; stabilized neutrals, pointwise) | absent | n/a | absent |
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
- C1b's Norm is partial: a judgment under cofibration hypotheses has a
  normal form at each instance satisfying them, not as a whole, which
  needs a normal system over the hypotheses; a stuck `com` at `bool`
  is neutral, its tube a system of normal forms, one per equation of
  its cofibration. Uniqueness of normal forms is not proved.
- C1b-SNe is that experiment's variant (ledger file
  `CartesianPaths_SNe.md`): C1b's syntax, with its own judgments for
  booleans with a non-dependent `if` and path types, without
  cofibrations; its headline theorems are in `audit/Cubical.v`.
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

## Coherence defects

A defect is a notion stated twice within one system, a
cell whose state is wrong, or any other finding of a review
(`docs/process/reviewing.md`), recorded with the files involved, what
fixing it gains, what builds on it, and a fix sized to one batch. When two systems state the same notion
differently, that is not a defect: it is how variants compare
techniques.


- **D3's notes are over the map's "Notes" rule** (review of D3,
  2026-10-20). D3's three notes in section 6 run to 24 lines, against
  about 15, and the third, on Dec, explains proofs: how completeness
  of conversion and of typing are proved, and how deep normalisation is
  computed in `Type`, which the files' headers already say. They grew
  past the rule with D3's Dec, after the trim of D3's notes. Fixing it
  keeps section 6 readable as the map's rule asks; nothing builds on
  the wording. Fix: cut the Dec note to its route and departures from
  D2 (Dec's judgments and preconditions are `inhabited`, and the
  intermediate tag's typing and reductions are too, decided
  2026-10-20), so that D3's notes fit in about 15 lines; no `.v` file
  changes.
- **D3 keeps two lemmas that nothing uses** (review of D3,
  2026-10-20). `neu_out_conv` in
  `MLTTUniverses/Algorithmic/ConvTransitivityBasics.v` and
  `dneu_red_whnf` in `MLTTUniverses/TypingProperties/DeepNormProperties.v`
  were written here, have no counterpart in D2 or LogRel-Coq, and are
  used nowhere in D3, D4 or the audit. Fixing it removes dead code that
  a later reader would take for API. Nothing builds on them. Fix:
  delete both; no headline statement changes.
