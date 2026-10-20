# System map

This map lists the systems Loquat plans to cover and how far each
property of each system is proved. Work is chosen from it
(`docs/process/selecting-work.md`), and each batch of work that lands
on `main` updates the cells it changed.

**States.**

- `present`: proved without axioms and listed in an audit file
  (`audit/Assumptions.v`, or `audit/Dependent.v` and
  `audit/DependentDec.v` for section 6).
- `partial`: proved for a fragment, or with a `TODO: stuck` stub; the
  notes say which.
- `absent`: not started.
- `n/a`: the property does not apply to the system.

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
| D3. D2 with a countable, cumulative hierarchy of Tarski universes with lifts (`MLTTUniverses/`) | present | present (weakening; substitution, by induction on derivations) | present (subject reduction) | present (weak-head, logical relation) | present (consistency, canonicity) | n/a | absent |
| D4. D3 with univalence and resizing as context variables (`MLTTUnivalence/`) | present | present (D3's, applied in D4's contexts) | present (subject reduction, D3's) | present (weak-head, D3's) | absent | n/a | absent |
| D5. The target: D4 with unit, booleans and binary sums (`MLTTTarget/`) | present | partial (weakening) | absent | absent | absent | n/a | absent |
| D2-W. Variant of D2 with weak J (`MLTTSigmaId_WeakJ/`) | present | present | present (subject reduction) | present (weak-head, logical relation; deep, from algorithmic conversion) | present (consistency, by translation into D2) | n/a | present (decision procedures) |

Notes.
- LogRel-Coq already proves these properties for a theory close to D1
  and D2, and adapting it is the expected route (`vision.md`). In D1 and
  D2, Safe means subject reduction, derived from the logical relation
  as LogRel-Coq derives it.
- D1 is adapted from LogRel-Coq at commit `9ca549d` with Σ and identity
  types removed (`MLTT/`, ledger section MLTT). Its Spec is
  LogRel-Coq's syntax, with terms and σ-calculus laws generated by
  Autosubst 2 on unscoped de Bruijn indices (`AutoSubst/`), contexts,
  intensional weakenings, weak-head normal forms and untyped weak-head
  reduction, proved deterministic (`Syntax/`); and its declarative
  judgments: well-formed contexts and types, typing, and typed
  conversion of types and terms with β, η for functions and the
  recursor's computation rules, all mutually inductive in `Type`
  (`DeclarativeTyping.v`), with typed reduction and neutral conversion
  (`DeclarativeInstances.v`) and generation (`DeclarativeInduction.v`).
  The judgments are bound to notation classes indexed by a tag, as
  upstream, so that the logical relation can later be stated once for
  declarative and algorithmic typing. LogRel-Coq's Smpl plugin is
  replaced by redefining one refolding tactic.
- D1's Stab: every declarative judgment is stable under well-formed
  weakenings, by one mutual induction
  (`TypingProperties/DeclarativeProperties.v`, `typing_wk`), and under
  well-typed substitutions, with convertible substitutions giving
  convertible results (`TypingProperties/Substitution.v`,
  `_typing_subst`, and the instance `TypingSubstLogRel` whose fields
  are `ty_subst`, `tm_subst`, `ty_conv_subst` and `tm_conv_subst`). Substitution follows,
  as in LogRel-Coq, from the fundamental lemma rather than from an
  induction on derivations. The weakening batch also adds LogRel-Coq's generic typing interface, the properties the
  logical relation assumes of a typing instance (`Generic*.v`), and
  shows that declarative typing with the weak neutral conversion is an
  instance (`TypingProperties/WeakDeclarativeInstance.v`).
- D1's logical relation is defined (`LogicalRelation/Definition/`), as
  in LogRel-Coq: a reducibility relation between two types, given as
  the graph of its term equality so that no induction-recursion is
  needed, at two levels, with cases for the universe, neutral types, Π
  types through polynomial packs, natural numbers and the empty type.
  It is stated over any instance of the generic typing interface. Its
  properties are proved as upstream (`LogicalRelation/Properties.v`):
  escape into typing and conversion, irrelevance of the witness and
  the level, symmetry and transitivity, so that reducibility is a
  partial equivalence, weakening, reflection of neutral terms, and
  closure under weak-head expansion. Each type former and its
  introductions and eliminators are reducible
  (`LogicalRelation/Introductions/`). Validity, the relation closed
  under substitution, is defined with its irrelevance, its partial
  equivalence and escape into the relation and typing (`Validity/`).
  Every rule is valid (`Validity/Introductions/`): variables, the
  universe, Π with abstraction, application, β and η, natural numbers
  with the recursor and its computation rules, and the empty type with
  its eliminator. These proofs use LogRel-Coq's PER tactics, written
  in Ltac2, which ships with `rocq-core` (`PERTactics.v`,
  `Validity/ValidityTactics.v`). The fundamental lemma collects these
  cases: every declarative judgment is valid, for any instance of the
  generic interface, and so are well-typed and convertible
  substitutions (`Fundamental/`, `Fundamental`, `Fundamental_subst`,
  `Fundamental_subst_conv`). It gives Stab's substitution half, and
  Safe, Norm and Cons below.
- D1's Safe is subject reduction: a well-typed term is convertible to
  each term it weak-head reduces to, so typed reduction follows untyped
  reduction, and likewise for types
  (`TypingProperties/SubjectReduction.v`, `subject_reduction_closed`,
  `subject_reduction_type_closed`). As in LogRel-Coq it rests on
  injectivity of the type constructors, read off the logical relation
  (`TypeConstructors.v`), and on the boundary lemmas, which need
  stability under substitution (`Boundary.v`). Progress is not stated
  separately: that every well-typed term reduces to a weak-head normal
  form is Norm.
- D1's Norm is weak-head normalisation: every well-typed term and every
  well-formed type reduces to a weak-head normal form
  (`TypingProperties/Normalisation.v`, `_tm_norm`, `_ty_norm`). As in
  LogRel-Coq the fundamental lemma is applied a second time, at a
  generic instance whose conversion only asks that both sides
  normalise (`NormalisationInstance.v`); escape at that instance is the
  statement. Deep normalisation, to normal forms under binders and up
  to η, follows as in LogRel-Coq from completeness of algorithmic
  conversion (Dec below): a derivation of `t ≅ t` is one of deep
  normalisation (`TypingProperties/DeepNormDefinition.v`,
  `DeepNormProperties.v`, `Algorithmic/DeepNormalisation.v`,
  `dnorm_tm_closed`, `dnorm_ty_closed`).
- D1's Cons has two parts. Consistency: no neutral term is typed in
  the empty context, so with weak-head normalisation and the
  classification of weak-head normal forms by type
  (`TypingProperties/WhClassification.v`) no closed term has the empty
  type (`TypingProperties/Consistency.v`, `consistency_closed`), as in
  LogRel-Coq. Canonicity: every closed term of type `tNat` is
  convertible to a numeral (`TypingProperties/Canonicity.v`,
  `nat_canonicity`). LogRel-Coq proves it from deep normalisation, which
  was not adapted when canonicity was; here it is an induction on the term's reducibility at
  `tNat`, which the fundamental lemma gives, with the neutral case
  ruled out by consistency's lemma.
- D1's Dec follows LogRel-Coq's algorithmic typing and checker. Its
  first step: declarative neutral conversion is sound, a partial equivalence and determines the types of its
  sides, and declarative typing with it is an instance of the generic
  interface (`TypingProperties/NeutralConv.v`, `NeutralConvPER.v`,
  `DeclarativeInstance.v`). The algorithmic judgments are defined, as
  in LogRel-Coq without Σ and identity types: typed algorithmic
  conversion, which reduces both sides to weak-head normal form and
  compares functions by η-expansion, and well-formedness, inference
  and checking over any conversion (`AlgorithmicJudgments.v`,
  `AlgorithmicInstances.v`, `AlgorithmicExamples.v`). They are sound
  for declarative typing (`Algorithmic/`): between well-typed sides an
  algorithmic conversion is a declarative one, and in a well-formed
  context an inferred type types its term and is convertible to any
  other of its types, and a checked term has its type
  (`Soundness.v`, `algo_conv_tm_sound_closed`,
  `algo_infer_sound_closed`, `algo_check_sound_closed`). As upstream,
  the proof bundles each algorithmic judgment with its
  pre-conditions and threads the invariants of each rule through an
  induction (`BundledConv.v`, `BundledTyping.v`). Algorithmic
  conversion is stable under weakening and under conversion of its
  context and type, its output type is unique, and conversion of
  terms at the universe is conversion of types (`ConvWeakening.v`,
  `ConvProperties.v`, `ConvConv.v`, `ConvConvAlgo.v`). Bundled
  algorithmic conversion is symmetric and transitive
  (`ConvSymmetry.v`, `ConvTransitivity.v`), and has the properties the
  generic interface asks of conversion (`ConvInstances.v`,
  `ConvNeuInstance.v`), so that declarative typing with it is an
  instance (`IntermediateConv.v`, `IntermediateInstance.v`).
  The fundamental lemma at that instance gives completeness of
  algorithmic conversion: declarative conversion implies algorithmic
  conversion (`ConvCompleteness.v`, `algo_conv_ty_complete_closed`,
  `algo_conv_tm_complete_closed`). Algorithmic typing is stable under
  weakening, infers a unique type, and infers the head of any
  declarative type (`TypingWeakening.v`, `TypingShapes.v`), and with
  completeness of conversion the algorithmic bundle is an instance of
  the generic interface (`AlgorithmicTyping.v`,
  `AlgorithmicInstance.v`). The fundamental lemma at that instance
  gives completeness of algorithmic typing: a declarative type is an
  algorithmic one, and a typed term infers a type convertible to its
  own and checks against it (`TypingCompleteness.v`,
  `algo_wf_ty_complete_closed`, `algo_infer_complete_closed`,
  `algo_check_complete_closed`); so types are unique up to conversion
  (`type_uniqueness`). Deep normalisation follows (Norm above), which
  the checker's termination proof needs. Untyped
  conversion is in a note below.
- D1's checker is written another way than LogRel-Coq's, which is a
  set of functions in the partial-function monad of its support
  library PartialFun, with separate proofs of termination, soundness
  and negative soundness. Here each part of the checker is a decision
  procedure into a sum type, a derivation or a proof that there is
  none, defined by recursion on the derivation that LogRel-Coq's
  termination proof inducts on; the negative answers come from
  inverting the syntax-directed algorithmic rules. Conversion is done:
  typed algorithmic conversion between well-typed sides is decided by
  recursion on deep normalisation of the left side, with the
  invariants of each rule giving the typing of the recursive calls,
  and so is declarative conversion (`Checker/DecisionBasics.v`,
  `ConvDecision.v`, `ConvDecisionClosed.v`, `conv_ty_dec_closed`,
  `conv_tm_dec_closed`). Type checking is decided by structural
  recursion on the term: inference, inference of a weak-head normal
  type and well-formedness of types in a well-formed context, and
  checking against a well-formed type, which compares the inferred type
  by the conversion decision (`Checker/TypingDecision.v`). With
  soundness and completeness of algorithmic typing, declarative typing
  at a well-formed type, typability, well-formedness of types and of
  contexts are decidable (`Checker/Decidability.v`, `typing_dec`,
  `well_typed_dec`, `wf_ty_dec`, `wf_ctx_dec`). The decisions are
  `Defined`, but they do not compute to an answer, since the
  normalisation proofs they use are opaque.
- D1 also has LogRel-Coq's untyped algorithmic conversion, for the
  typed against untyped conversion experiment below: terms and types
  are compared alike, without their types, and η for functions
  expands the side that is not an abstraction
  (`UntypedConversion.v`). Between well-typed sides it implies
  declarative conversion (`Algorithmic/UConvInvariants.v`,
  `UConvSoundness.v`, `uconv_tm_sound_closed`). Its soundness proof
  needs only a few invariants beyond the typed ones, for the
  abstraction rules and the neutral eliminators, since it reuses the
  typed invariants at the types the declarative side provides.
  Conversely, a bundled typed algorithmic conversion is an untyped one,
  and so is a declarative conversion
  (`Algorithmic/UConvCompleteness.v`, `bundled_conv_uconv`,
  `uconv_tm_complete_closed`). The η rule of typed conversion compares
  the applications of both sides to a fresh variable, so the proof
  strengthens untyped conversion, removing a variable that neither
  side uses (`Algorithmic/UConvStrengthening.v`, `algo_uconv_str`).
  Between well-typed sides, an untyped conversion is also a typed
  algorithmic one, so on well-typed terms the untyped, typed and
  declarative conversions agree (`Algorithmic/UConvInvariantsRed.v`,
  `UConvTyped.v`, `uconv_tconv`; `UConvClosed.v`,
  `uconv_tm_tconv_closed`, `uconv_tm_decl_iff`). This direction
  needs weak-head normalisation, to reduce the type at which terms are
  compared, and goes through soundness and completeness of typed
  conversion to compare neutrals at any type.
  Algorithmic typing over untyped conversion, under the tag `ual`, is
  sound by the generic typing invariants, which ask only that the
  conversion be sound (`Algorithmic/UTyping.v`), and in a well-formed
  context translates to and from typing over typed conversion
  (`UTypingTyped.v`, `ual_al_typing`, `al_ual_typing`). So it is
  complete and decidable, by the typed decision carried across rather
  than by LogRel-Coq's separate untyped checker
  (`Checker/UTypingDecision.v`, `ual_check_complete_closed`,
  `ual_check_dec`).
- D2 is adapted from LogRel-Coq at the same commit as D1, keeping its
  Σ and identity types (`MLTTSigmaId/`, ledger section MLTTSigmaId). Its
  terms have constructors that D1's lack, so every file that mentions
  terms is restated; D1's term-independent files (`Utils`, `Tactics`,
  the Autosubst support library, `BasicAst`) were imported from `MLTT`,
  the first import between two systems in the map, and since 2026-10-19
  come from the library `LibLogRel`. Its Spec is D1's
  with pairs, projections, identity types, `refl` and J: their normal
  and neutral forms, the reductions of projections on pairs and of J on
  `refl` (`Syntax/`), and the declarative rules, with η for pairs and
  J's judgmental computation rule `TermIdElimRefl`
  (`DeclarativeTyping.v`). The five mutual judgments are laid out with
  several premises to a line, so that they fit in one file of at most
  250 lines. `Examples.v` has an example of each judgment, among them
  η for pairs and J on `refl` (`conv_pair_eta`, `conv_idelim_refl`).
- D2's Stab: every declarative judgment is stable under well-formed
  weakenings (`TypingProperties/DeclarativeProperties.v`, `typing_wk`),
  and under well-typed substitutions, with convertible substitutions
  giving convertible results (`TypingProperties/Substitution.v`,
  `ty_subst`, `tm_subst`, `ty_conv_subst`, `tm_conv_subst`), from the
  fundamental lemma as in D1. The
  generic typing interface (`Generic*.v`) and the weak declarative
  instance (`TypingProperties/WeakDeclarativeInstance.v`) are D1's with
  the fields for Σ and identity types kept. The mutual induction does
  not fit in one file with the new cases, so the cases for the terms
  and term conversions of Σ and identity types are lemmas over global
  predicates (`TypingProperties/WeakeningCases.v`), applied by name.
- D2's logical relation is defined (`LogicalRelation/Definition/`), as
  D1's with LogRel-Coq's cases for Σ types, through the same
  polynomial packs as Π types (`Sig.v`), and for identity types, whose
  reducible terms are `refl` of reducibly convertible terms and
  neutral terms (`Id.v`). The rebundled forms for Σ and identity types
  are split out of `Helper.v` into `HelperSigId.v` for the size limit.
  `LogicalRelation/Examples.v` shows the Σ type of two copies of ℕ
  reducible (`lr_sig_nat`). Its properties are proved as upstream, with
  the Σ and identity cases kept (`LogicalRelation/Properties.v`):
  escape, irrelevance, symmetry, transitivity, weakening, reflection of
  neutral terms and closure under weak-head expansion. Four of D1's
  files outgrow the size limit with the new cases, so each is split
  into a file of per-former lemmas (`SymmetryLemmas.v`,
  `WeakeningLemmas.v`, `NeutralLemmas.v`, `ReductionLemmas.v`) and the
  file of the main theorem, which re-exports it; irrelevance and
  transitivity for Σ and identity types are in `IrrelevanceSigId.v`
  and `TransitivityLemmasSigId.v`. Each type former and its
  introductions and eliminators are reducible
  (`LogicalRelation/Introductions/`), as in D1 and for Σ types, pairs,
  projections and η (`Sigma.v`, `SigmaPair.v`), and for identity types,
  `refl` and J (`Id.v`). Validity is defined with its irrelevance, its
  partial equivalence and escape (`Validity/`), as D1's, which has no
  case for a type former. Every rule is valid
  (`Validity/Introductions/`): D1's, with D1's PER tactics imported
  from `LibLogRel` (`Validity/ValidityTactics.v`), and the rules for Σ types,
  the projections, pairs and η (`Sigma.v`, `SigmaPair.v`), and for
  identity types, `refl`, J and J's computation rule on `refl`
  (`Id.v`, `IdElim.v`, `IdElimReflValid`). The fundamental lemma
  collects these cases, D1's and those of Σ and identity types
  (`Fundamental/CasesSig.v`, `CasesId.v`), which upstream's proofs
  give unchanged: every declarative judgment is valid, and so are
  well-typed and convertible substitutions (`Fundamental/Fundamental.v`,
  `Fundamental`, `Fundamental_subst`, `Fundamental_subst_conv`). Cons
  is its last consequence here.
- D2's Safe is subject reduction, as D1's: a well-typed term is
  convertible to each term it weak-head reduces to, and likewise for
  types (`TypingProperties/SubjectReduction.v`,
  `subject_reduction_closed`, `subject_reduction_type_closed`), with
  the cases for projections of pairs and for J on `refl`. It rests on
  injectivity of the type constructors, Σ and identity types included
  (`TypeConstructors.v`, `TypeInjectivity.v`), on the boundary lemmas
  (`Boundary.v`), and on stability under context conversion, with that
  of the context of J's motive (`ConvCtx.v`, `idElimMotiveCtxConv`).
  `Boundary.v` and `TypeInjectivity.v` are over 250 lines and stay
  whole, each one subject as upstream, under the guideline of
  2026-10-18.
- D2's Norm is weak-head normalisation, as D1's: every well-typed term
  and every well-formed type reduces to a weak-head normal form
  (`TypingProperties/Normalisation.v`, `_tm_norm`, `_ty_norm`), by the
  fundamental lemma at the generic instance whose conversion only asks
  that both sides normalise (`NormalisationInstance.v`), which gains
  the cases of pairs, projections and J. Deep normalisation follows,
  as in D1, from completeness of algorithmic conversion (Dec below): a
  derivation of `t ≅ t` is one of deep normalisation, which compares
  pairs by their projections and has projections and J as deep
  neutrals (`TypingProperties/DeepNormDefinition.v`,
  `DeepNormProperties.v`, `Algorithmic/DeepNormalisation.v`,
  `dnorm_tm_closed`, `dnorm_ty_closed`).
- D2's Cons is D1's. Consistency: no neutral term, projections and J
  included, is typed in the empty context, so with weak-head
  normalisation and the classification of weak-head normal forms by
  type, which gains pairs at Σ types and `refl` at identity types
  (`TypingProperties/WhClassification.v`, `sig_isPair`, `id_isId`), no
  closed term has the empty type (`TypingProperties/Consistency.v`,
  `consistency_closed`). Canonicity: every closed term of type `tNat`
  is convertible to a numeral (`TypingProperties/Canonicity.v`,
  `nat_canonicity`), by D1's induction on reducibility at `tNat`.
- D2's Dec follows D1's, in D1's order. Its first step is D1's with
  the cases of projections and J: declarative neutral conversion is
  sound, a partial equivalence and determines the types of its sides,
  and declarative typing with it is an instance of the generic
  interface (`TypingProperties/NeutralConv.v`, `NeutralConvPER.v`,
  `DeclarativeInstance.v`). The algorithmic judgments are D1's with
  LogRel-Coq's rules for Σ and identity types: Σ types and identity
  types compared componentwise, pairs compared by their projections,
  projections and J as neutral eliminators, and inference rules for
  each new former (`AlgorithmicJudgments.v`, `AlgorithmicInstances.v`,
  `AlgorithmicExamples.v`, `conv_tm_red_pair_eta`, `inf_pair`).
  They are sound for declarative typing (`Algorithmic/`): between
  well-typed sides an algorithmic conversion is a declarative one, and
  in a well-formed context an inferred type types its term and is
  convertible to any other of its types, and a checked term has its
  type (`Soundness.v`, `algo_conv_tm_sound_closed`,
  `algo_infer_sound_closed`, `algo_check_sound_closed`). As in D1 the
  proof bundles each judgment with its pre-conditions and threads the
  invariants of each rule through an induction (`BundledConv.v`,
  `BundledTyping.v`); the invariants of the rules for Σ and identity
  types are in `ConvInvariantsSigId.v`. Algorithmic conversion is
  stable under weakening and under conversion of its context and type,
  its output type is unique, and conversion of terms at the universe is
  conversion of types (`ConvWeakening.v`, `ConvProperties.v`,
  `ConvConv.v`, `ConvConvAlgo.v`). Bundled algorithmic conversion is
  symmetric and transitive (`ConvSymmetry.v`, `ConvTransitivity.v`),
  and has the properties the generic interface asks of conversion
  (`ConvInstances.v`, `ConvNeuInstance.v`), so that declarative typing
  with it is an instance (`IntermediateConv.v`,
  `IntermediateInstance.v`). The fundamental lemma at that instance
  gives completeness of algorithmic conversion: declarative conversion
  implies algorithmic conversion (`ConvCompleteness.v`,
  `algo_conv_ty_complete_closed`, `algo_conv_tm_complete_closed`).
  Algorithmic typing is stable under weakening, infers a unique type,
  and infers the head of any declarative type, Σ types included
  (`TypingWeakening.v`, `TypingShapes.v`, `infer_sig`), and with
  completeness of conversion the algorithmic bundle is an instance of
  the generic interface (`AlgorithmicTyping.v`,
  `AlgorithmicInstance.v`). The fundamental lemma at that instance
  gives completeness of algorithmic typing: a declarative type is an
  algorithmic one, and a typed term infers a type convertible to its
  own and checks against it (`TypingCompleteness.v`,
  `algo_wf_ty_complete_closed`, `algo_infer_complete_closed`,
  `algo_check_complete_closed`); so types are unique up to conversion
  (`type_uniqueness`). Deep normalisation follows (Norm above), which
  the checker's conversion decision recurses on. The checker is
  written as D1's, a decision procedure into a sum type defined by
  recursion on the derivation that LogRel-Coq's termination proof
  inducts on. Conversion is done: typed algorithmic conversion between
  well-typed sides is decided by recursion on deep normalisation of the
  left side, pairs by deciding their projections and J by deciding its
  scrutinee, motive and branch, and so is declarative conversion
  (`Checker/DecisionBasics.v`, `ConvDecision.v`,
  `ConvDecisionClosed.v`, `conv_ty_dec_closed`, `conv_tm_dec_closed`).
  Type checking is decided as in D1, by structural recursion on the
  term, with LogRel-Coq's cases for Σ types, pairs, projections,
  identity types, `refl` and J (`Checker/TypingDecision.v`), and so
  are declarative typing at a well-formed type, typability and
  well-formedness of types and of contexts (`Checker/Decidability.v`,
  `typing_dec`, `well_typed_dec`, `wf_ty_dec`, `wf_ctx_dec`). As in D1
  the decisions are `Defined` but do not compute to an answer.
- D2 keeps LogRel-Coq's judgmental J (decided 2026-10-18), so the
  adaptation stays close to its source. LogRel-Coq has the rule at four
  levels: declarative conversion (`TermIdElimRefl` in
  `DeclarativeTyping.v`), untyped reduction (`idElimRefl`), the generic
  typing interface (`redtm_idElimRefl`), and the logical relation
  (`IdElimReflValid`, `FundTmEqIdElimRefl`). These were read at commit
  `9ca549d`, the head of its default branch, on 2026-10-18.
- D2-W has weak J: J's computation rule on `refl` holds as a
  propositional equality, not a judgmental one. It is listed last so
  that the ladder comes first.
- D2-W's Spec is D2's, restated in `MLTTSigmaId_WeakJ/` (ledger section
  MLTTSigmaId_WeakJ) without J's computation rule (decided 2026-10-19 by
  the batch that wrote it). J has no reduction, so it is a neutral term
  whatever its last argument, and its neutral conversion compares that
  argument by conversion. A new term `tIdElimComp A x P hr`, also
  neutral, has type `tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl
  A x)) hr`, with its typing, congruence and neutral conversion rules
  (`DeclarativeTyping.v`, `DeclarativeInstances.v`). `Examples.v` shows
  that J on `refl` is neutral and does not reduce
  (`nored_idelim_refl`), and types the computation term
  (`ty_idelim_comp`). Closed neutral terms now exist, so D2-W's Cons
  cannot follow D2's argument that no neutral term is closed;
  canonicity in D2's sense fails (J on `refl` at `ℕ` is a closed
  neutral of `ℕ`), and consistency needs another route, such as
  translating D2-W into D2.
- D2-W's Stab: every declarative judgment is stable under
  well-formed weakenings (`TypingProperties/DeclarativeProperties.v`,
  `typing_wk`, with the cases of `tIdElimComp` in
  `WeakeningCasesIdComp.v`). The batch also restates D2's generic typing
  interface (`Generic*.v`) without J's reductions, with J's neutral
  conversion comparing its last argument by conversion and with fields
  for `tIdElimComp`, and shows that declarative typing with the weak
  neutral conversion is an instance
  (`TypingProperties/WeakDeclarativeInstance.v`). Every declarative
  judgment is also stable under well-typed substitutions, with
  convertible substitutions giving convertible results
  (`TypingProperties/Substitution.v`, `ty_subst`, `tm_subst`,
  `ty_conv_subst`, `tm_conv_subst`), from the fundamental lemma.
- D2-W's logical relation is D2's, restated over D2-W's generic typing
  interface (`LogicalRelation/Definition/`), with its properties
  (`LogicalRelation/Properties.v`): escape, irrelevance, symmetry and
  transitivity, weakening, reflection of neutral terms and closure
  under weak-head expansion. No file of it mentions J: reducible terms
  of an identity type reduce to `refl` or to a neutral, as in D2.
  Each type former and its introductions and eliminators are reducible
  (`LogicalRelation/Introductions/`), as in D2 but for J: J and
  `tIdElimComp` are neutral, so they are reducible by reflection, with
  no case on the last argument of J (`Introductions/Id.v`,
  `idElimCongRed`, `idElimCompCongRed`). Validity is D2's, with its
  irrelevance, partial equivalence and escape (`Validity/`). Every
  rule is valid (`Validity/Introductions/`), as in D2, but for J's
  computation rule, which D2-W lacks: `tIdElimComp` is valid in its
  place (`IdElim.v`, `IdElimCompValid`). The fundamental lemma collects
  these cases: every declarative judgment of D2-W is valid, and so are
  well-typed and convertible substitutions (`Fundamental/`,
  `Fundamental`, `Fundamental_subst`, `Fundamental_subst_conv`), with
  the cases of `tIdElimComp` in `Fundamental/CasesId.v`
  (`FundTmIdElimComp`, `FundTmEqIdElimComp`).
- D2-W's Safe is subject reduction, as D2's: a well-typed term is
  convertible to each term it weak-head reduces to, and likewise for
  types (`TypingProperties/SubjectReduction.v`,
  `subject_reduction_closed`, `subject_reduction_type_closed`). The
  files are D2's (`TypeConstructors.v`, `TypeInjectivity.v`,
  `ConvCtx.v` and the rest) but for the boundary lemmas
  (`Boundary.v`, `boundary`), which lose the case of J's computation
  rule and gain the cases of `tIdElimComp`: its type is well formed,
  and both sides of its congruence have that type. J has no reduction,
  so subject reduction has no case for it.
- D2-W's Norm is weak-head normalisation, as D2's: every well-typed
  term and every well-formed type reduces to a weak-head normal form
  (`TypingProperties/Normalisation.v`, `_tm_norm`, `_ty_norm`), by the
  fundamental lemma at the generic instance whose conversion only asks
  that both sides normalise (`NormalisationInstance.v`). That instance
  is D2's without J's reductions; J and `tIdElimComp` are neutral
  whatever their arguments, so their neutral conversion holds at once.
  Deep normalisation follows, as in D2, from completeness of
  algorithmic conversion (Dec below): J and `tIdElimComp` are deep
  neutrals whose arguments, J's last one included, deeply normalise
  (`TypingProperties/DeepNormDefinition.v`, `DeepNormProperties.v`,
  `Algorithmic/DeepNormalisation.v`, `dnorm_tm_closed`,
  `dnorm_ty_closed`).
- D2-W's Cons is consistency, by translation into D2 (owner decision of
  2026-10-19). The translation lives in its own directory,
  `MLTTSigmaId_WeakJ_to_MLTTSigmaId/`, which imports both systems
  (`docs/standards/systems-and-layers.md`), the first translation
  between systems in the collection. It sends `tIdElimComp A x P hr` to
  `tRefl P[tRefl A x .: x..] hr` and every other constructor to its
  namesake, and commutes with renaming and substitution (`Syntax.v`).
  Every declarative judgment of D2-W is sent to one of D2
  (`Typing.v`, `tr_typing`): the rules of `tIdElimComp` become
  reflexivity and its congruence, retyped by D2's computation rule for
  J. So a closed term of the empty type in D2-W would give one in D2,
  and D2's `consistency_closed` refutes it (`Consistency.v`,
  `consistency_closed`). Canonicity in D2's sense fails in D2-W and is
  not claimed.
- D2-W's Dec follows D2's, in D2's order. Its first step is D2's with
  J's last argument compared by conversion and with the cases of
  `tIdElimComp`: declarative neutral conversion is sound, a partial
  equivalence and determines the types of its sides, and declarative
  typing with it is an instance of the generic interface
  (`TypingProperties/NeutralConv.v`, `NeutralConvPER.v`,
  `DeclarativeInstance.v`). The type of `tIdElimComp` respects
  conversion of its arguments (`NeutralConvPER.v`,
  `idElimComp_ty_conv`). The algorithmic judgments are D2's
  (`AlgorithmicJudgments.v`, `AlgorithmicInstances.v`), but J's
  algorithmic neutral conversion compares its parameters and its last
  argument by conversion, as the generic `convneu_IdElim` does, and
  `tIdElimComp` has rules for neutral conversion and inference
  (`AlgorithmicExamples.v`, `conv_neu_idelim_refl`, `inf_idelim_comp`).
  Algorithmic conversion and typing are sound (`Algorithmic/`,
  `algo_conv_sound`, `algo_typing_sound_generic`, `bn_typing_sound`),
  by D2's bundled induction principles (`BundledConv.v`,
  `BundledTyping.v`); J's invariants need no inversion of its last
  argument's type, since its parameters are compared directly
  (`ConvInvariantsSigId.v`), and `tIdElimComp` has its own invariants
  and typing case. Algorithmic conversion is stable under weakening and
  under a change of context and type to convertible ones, and its
  neutral output type is unique (`ConvWeakening.v`, `ConvProperties.v`,
  `ConvConv.v`, `ConvConvAlgo.v`); J's case needs no classification of
  its last argument, so D2's `idElimConv` is left out of
  `TypingProperties/WhClassification.v`. Bundled algorithmic conversion
  is symmetric and transitive across convertible contexts
  (`ConvSymmetry.v`, `ConvTransitivity.v`), and has the properties the
  generic interface asks of conversion (`ConvInstances.v`,
  `ConvNeuInstance.v`, with the cases of J and `tIdElimComp` written
  here), so that declarative typing with it is an instance
  (`IntermediateConv.v`, `IntermediateInstance.v`, without the cases of
  J's reduction). The fundamental lemma at that instance gives
  completeness of algorithmic conversion (`ConvCompleteness.v`,
  `algo_conv_ty_complete_closed`, `algo_conv_tm_complete_closed`).
  Algorithmic typing is stable under weakening, infers a unique type,
  and infers the head of any declarative type (`TypingWeakening.v`,
  `TypingShapes.v`), and the algorithmic bundle is an instance of the
  generic interface (`AlgorithmicTyping.v`, `AlgorithmicInstance.v`,
  with the case of `tIdElimComp` and without those of J's reduction).
  Completeness of algorithmic typing follows, and types are unique up
  to conversion (`TypingCompleteness.v`, `algo_wf_ty_complete_closed`,
  `algo_infer_complete_closed`, `algo_check_complete_closed`,
  `type_uniqueness`). Deep normalisation follows (Norm above), which
  the checker's conversion decision recurses on. The checker is D2's.
  Conversion is done: typed algorithmic conversion between well-typed
  sides is decided by recursion on deep normalisation of the left side,
  J and `tIdElimComp` by deciding each of their arguments in turn, and
  so is declarative conversion (`Checker/DecisionBasics.v`,
  `ConvDecision.v`, `ConvDecisionClosed.v`, `conv_ty_dec_closed`,
  `conv_tm_dec_closed`). Type checking is decided as in D2, by
  structural recursion on the term, with a case for `tIdElimComp`
  that checks its four arguments as J's first four
  (`Checker/TypingDecision.v`), and so are declarative typing at a
  well-formed type, typability and well-formedness of types and of
  contexts (`Checker/Decidability.v`, `typing_dec`, `well_typed_dec`,
  `wf_ty_dec`, `wf_ctx_dec`). As in D2 the decisions are `Defined` but
  do not compute to an answer.
- D3 decides how universes are encoded. The expected choice is a
  logical relation indexed by universe level and built by well-founded
  recursion, as `graded-type-theory` builds one.
- D3's Spec is D2's, restated in `MLTTUniverses/` (ledger section
  MLTTUniverses), with LogRel-Coq's universe à la Russell replaced by
  Tarski universes written here (decided 2026-10-18 by the batch that
  wrote them, as this note leaves the encoding to D3). Each level
  `l : nat` has a universe `U l`, which is a type and not a term. Its
  terms are codes: `cNat l`, `cEmpty l`, `cU l j` for `j < l`, and
  `cProd`, `cSig` and `cId`, whose levels are those of their parts;
  base codes carry their level so that every term has one type up to
  conversion. Decoding `tEl` turns a code into a type, and the lift
  `cLift` takes a code of `U l` to one of `U (S l)`. Decoding and lifts
  are eliminators of the universes: they compute on every code, by
  weak-head reduction and by conversion rules
  (`Syntax/UntypedReduction.v`, `DeclarativeTyping.v`), and the
  decoding of a lifted neutral code reduces to the decoding of the
  code, so that `El (lift a) ≅ El a` for every code `a`, variables
  included. Reduction stays deterministic (`ored_det`): that rule fires
  only on a neutral, and a neutral decoding is one of a neutral that is
  not a lift (`isLift`, `Syntax/NormalForms.v`). Cumulativity is by
  lifts, not by subtyping. Examples cover each judgment, the
  polymorphic identity and the decoding of a lifted variable
  (`ExamplesUniverses.v`, `ty_poly_id`, `conv_el_lift`).
- D3's Stab is present: every declarative judgment is stable under
  well-formed weakenings (`TypingProperties/DeclarativeProperties.v`,
  `typing_wk`). The cases for decoding, codes and lifts are lemmas
  over D2's global predicates (`TypingProperties/WeakeningCasesUniv.v`).
  The generic interface (`Generic*.v`) and the weak declarative
  instance (`TypingProperties/WeakDeclarativeInstance.v`) are D2's with
  the fields of the Russell universe replaced by fields for `U l`,
  codes, decoding and the reductions of decoding and lifts. Every
  declarative judgment is also stable under a well-typed substitution,
  the same one on both sides of a conversion
  (`TypingProperties/Substitution.v`, `typing_subst`, with single
  substitution `typing_subst1`), proved by induction on derivations
  rather than from a fundamental lemma as in D1 and D2 (decided
  2026-10-19 by the batch that wrote it); the lemmas on well-typed
  substitutions are in `TypingProperties/SubstitutionBasics.v`.
  Functionality in convertible substitutions follows from the
  fundamental lemma at the declarative instance: convertible
  substitutions are related by every validity relation of their
  context, so types, terms and conversions under them give
  conversions, as `inhabited` statements since the relation is in
  `Prop` (`TypingProperties/SubstitutionConv.v`, `VCtx_ConvSubst`,
  `typing_subst_conv`, with single substitution `typing_subst1_conv`).
  Every declarative judgment is stable under context conversion, from
  `typing_subst` at the identity substitution: as derivations, given
  that both contexts are well-formed (`TypingProperties/Stability.v`,
  `_stability`, `_stability1`), and as `inhabited` statements without
  that premise, with symmetry and transitivity of context conversion
  and the context of J's motive (`TypingProperties/ConvCtx.v`,
  `conv_ctx_wf`, `stability`, `stability1`, `idElimMotiveCtxConv`).
- D3 has a universe `U j` for every `j` and no impredicative sort, but
  its metatheory takes the McTT route (owner decision, backlog,
  2026-10-19): a PER model with `per_univ_elem` by well-founded
  recursion on the level, quantifying over relations inside `Prop`, as
  McTT's does. LogRel-Coq's encoding needs a larger Rocq universe at
  each level, so it cannot be indexed by a natural number without
  induction-recursion (experiment "Predicative hierarchy for D3's
  relation").
- D3's logical relation is defined (`LogicalRelation/Definition/`),
  over D3's generic typing interface. Unlike D1's and D2's, it is in
  `Prop`: each case takes the relation on terms it relates its types
  with as an argument, and holds for any relation equivalent to the one
  it defines, as McTT's `per_univ_elem`, so that the universe case at
  level `l` quantifies over the relations of the levels below without
  a larger Rocq universe. The cases follow LogRel-Coq's: universes
  `U j` for `j < l`, whose terms are codes with their decodings related
  at level `j`, together with their lifts: for every `n` the `n`-fold
  lifts of related codes reduce to convertible codes of `U (n + j)`,
  and the decodings of their lifts, any number of times on each side,
  are related at level `j` (`Definition/Universe.v`, `URedTmEq`,
  `UCodeEq`; written here, since the decoding of a lifted Π code
  reduces through the lifts of its parts, whose reductions the generic
  interface gives only after subject reduction); neutral types, the decodings of neutral codes that are
  not lifts; Π and Σ, whose domains and codomains give families of
  term relations indexed by terms; ℕ, the empty type, and identity
  types, whose carrier's relation is a partial equivalence by
  assumption (`Def.v`, `LR`). The relation at each level is built from
  those below by structural recursion on the level (`LogRelBelow`,
  `LogRel`). `LogicalRelation/Examples.v` derives what the experiment
  asked of a model: `U 0` is reducible at level 1 and its code is a
  reducible term of `U 1` at level 2 (`red_U0`, `red_code_U0`). Since
  the relation is in `Prop`, the typing judgments it yields, which are
  in `Set`, come out of escape as `inhabited` statements: reducibly
  convertible types are well-formed and convertible, and reducibly
  equal terms well-typed and convertible (`LogicalRelation/Escape.v`,
  `escape`, `escapeTm`). The relation is cumulative: what holds at a
  level holds at every higher one with the same term relation
  (`LogicalRelation/Cumulativity.v`, `LogRel_cumu`), as McTT proves
  it, which the lifts of codes need. It is irrelevant: two derivations
  with the same left type, at any levels, have equivalent term
  relations, so reducibly equal terms stay so at every level at which
  their type is reducible (`LogicalRelation/Irrelevance.v`,
  `LogRel_irrel`, `RedTmEq_level`). It is symmetric: a derivation
  relating `A` to `B` gives one relating `B` to `A` with the flipped
  term relation, as in LogRel-Coq, so the term relation of a type
  related to itself is symmetric and irrelevance holds on the right
  (`LogicalRelation/Symmetry.v`, `LogRel_sym`, `RedTmEq_sym`,
  `LogRel_irrel_right`; the cases in `SymmetryCases.v`). It is
  transitive: derivations relating `A` to `B` and `B` to `C`, at any
  levels, give one relating `A` to `C` with the first term relation,
  and related terms compose, so the term relation of a type related to
  itself is a partial equivalence (`LogicalRelation/Transitivity.v`,
  `LogRel_trans`, `LogRel_PER`, `RedTmEq_trans`; the cases in
  `TransitivityCases.v`, `TransitivityParam.v` and
  `TransitivityParts.v`). For transitivity, a reducible neutral type
  records each code's neutral self-conversion at its own universe and
  the conversion of the decodings, since neutral conversions of the
  codes at two different universes do not compose. It is stable
  under well-formed weakenings: types related at a level stay related
  at that level in every context that weakens theirs, with a term
  relation that holds of the weakened related terms
  (`LogicalRelation/Weakening.v`, `LogRel_wk`, `RedTyEq_wk`,
  `RedTmEq_wk`; the cases in `WeakeningCases.v` and
  `WeakeningParam.v`). Π and Σ need no
  induction, their parts being Kripke-quantified already; a weakened
  identity type's carrier relation is a partial equivalence by
  symmetry and transitivity. It is closed under weak-head expansion:
  a type that reduces to a reducible type is reducible with the same
  term relation, and terms that reduce to related terms are related
  (`LogicalRelation/Reduction.v`, `LogRel_redSubst`,
  `RedTyEq_redSubst`, `LogRel_redSubstTm`, `LogRel_redSubstTmEq`,
  `RedTmEq_redSubst`), by cases on the derivation, the universe case
  using the closure of the lower level for the decodings. Neutrals
  reflect into it: convertible neutrals that are not lifts are related
  by the term relation of every reducible type, the decodings of such
  neutral codes are reducible at every level, and the last variable is
  reducible (`LogicalRelation/Neutral.v`, `LogRel_reflect`,
  `RedTmEq_neu`, `RedTyEq_neu`, `RedTmEq_var0`; the cases in
  `NeutralCases.v` and `NeutralParam.v`). The side condition is new
  here: the decoding of a lifted neutral code reduces to the decoding
  of the code, whose neutral conversion the generic interface cannot
  recover from the lift's, and reflection never builds a lift, so
  variables and neutral eliminations are covered. A derivation at a Π
  or Σ type is of the matching case, with the type's parts as its
  domain and codomain, and one at a universe, ℕ or the empty type is
  of the matching case (`LogicalRelation/Inversion.v`,
  `LogRel_prod_inv`, `LogRel_sig_inv`, `LogRel_U_inv`,
  `LogRel_nat_inv`, `LogRel_empty_inv`). The Π type of a domain
  reducible in every weakening and of a codomain reducible at every
  pair of reducibly equal arguments is reducible, codomains at
  reducibly equal arguments are reducibly convertible, applications of
  reducibly equal functions to reducibly equal arguments are reducibly
  equal, and so are simple arrows of reducible types
  (`LogicalRelation/Introductions/Pi.v`, `RedTyEq_prod`,
  `RedTyEq_cod_subst`, `RedTmEq_app`, `RedTyEq_arr`; the domain of a
  reducible Π type is reducible, `RedTyEq_prod_dom`), and abstractions
  over types convertible to the domain, whose bodies map reducibly
  equal arguments to reducibly equal results, are reducibly equal
  (`Introductions/Lambda.v`, `RedTmEq_lam`, their conversion coming
  from η and the applications); reducible functions whose
  applications to reducibly equal arguments are reducibly equal, in
  every weakening, are reducibly equal, so the η-expansion of a
  reducible function is reducibly equal to it (`Introductions/Eta.v`,
  `RedTmEq_funext`, `RedTmEq_eta`); the term
  relations of the parts are reducible equality at the left type,
  which every derivation's relation is equivalent to, and reducible
  equality is transported along reducibly convertible types
  (`LogicalRelation/Conversion.v`, `LogRel_RedTmEq`, `RedTmEq_conv`).
  The universe `U j` is reducible at every level above `j`, reducibly
  equal codes have reducibly convertible decodings at level `j`, and
  codes reducing to convertible codes with reducibly convertible
  decodings are reducibly equal
  (`LogicalRelation/Introductions/Universe.v`, `RedTyEq_U`,
  `RedTmEq_U_El`, `RedTmEq_U_intro`). ℕ, zero and successor are
  reducible, the code `cNat j` is a reducible term of `U j`, and the
  recursor maps reducibly equal arguments to reducibly equal results
  (`Introductions/Nat.v`, `RedTyEq_nat`, `RedTmEq_zero`,
  `RedTmEq_succ`, `RedTmEq_cNat`, `RedTmEq_natElim`); so are the empty
  type, its code and its eliminator (`Introductions/Empty.v`,
  `RedTyEq_empty`, `RedTmEq_cEmpty`, `RedTmEq_emptyElim`). The Σ type
  of reducible parts is reducible, its domain and codomains at
  reducibly equal arguments are reducibly convertible, the projections
  of reducibly equal terms are reducibly equal, and so are pairs of
  reducibly equal components (`Introductions/Sigma.v`,
  `RedTyEq_sig`, `RedTyEq_sig_dom`, `RedTyEq_sig_cod`, `RedTmEq_fst`,
  `RedTmEq_snd`; `Introductions/SigmaPair.v`, `RedTmEq_pair`), the
  Kripke families of Π and Σ being instantiated at the identity and at
  the last variable as in LogRel-Coq (`LogicalRelation/InstKripke.v`).
  A derivation at an identity type is of the matching case
  (`LogRel_Id_inv`). The identity type of reducibly equal endpoints is
  reducible, with reducible equality at the carrier as its carrier's
  relation; so is the code `cId` of a reducible code and endpoints;
  reflexivities at terms related to both endpoints are reducibly
  equal; and J maps reducibly equal arguments to reducibly equal
  results, by cases on the normal form of the equality proof
  (`Introductions/Id.v`, `RedTyEq_Id`, `RedTmEq_cId`,
  `RedTmEq_refl_gen`, `RedTmEq_refl`; `Introductions/IdElim.v`,
  `RedTmEq_IdElim`). The codes of universes, Π and Σ are reducible
  terms of `U j` when their parts are, the codomain code being a Kripke
  family over the domain's decoding (`Introductions/Codes.v`,
  `RedTmEq_cU`, `RedTmEq_cProd`, `RedTmEq_cSig`), and their lifts reduce
  to the codes of the lifts of their parts. The lift of reducibly equal
  codes of `U j` is reducibly equal at `U (S j)`, and the decoding of a
  lift is reducibly convertible to that of the code
  (`Introductions/Lift.v`, `RedTmEq_cLift`, `RedTyEq_El_lift`). The
  fundamental lemma is proved (below). Its judgments are defined
  (`Validity/Validity.v`), in `Prop` and homogeneous in contexts as
  the relation is, after McTT's `per_ctx_env` rather than D1's and
  D2's validity from LogRel-Coq: a valid context carries a relation on
  substitutions into well-formed contexts (`VCtx`), and valid types
  and terms are reducibly convertible and equal under related
  substitutions (`VTyEq`, `VTmEq`). Two relations of one context are
  equivalent, and the relation is a partial equivalence, stable under
  weakening (`Validity/Properties.v`, `VCtx_irrel`, `VCtx_sym`,
  `VCtx_trans`, `VCtx_wk`); it relates the identity substitution to
  itself, so valid types and terms are reducible and escape to typing
  (`Validity/Escape.v`, `VCtx_id`, `VTyEq_escape`, `VTmEq_escape`).
  Valid conversion and equality are symmetric and transitive, hold at
  every higher level, and terms valid at a type are valid at a type
  valid-convertible to it; a valid type extends a valid context
  (`Validity/Structural.v`, `VTmEq_conv`, `VCtx_snoc`). Variables of a
  valid context are valid at their types, at some level
  (`Validity/Introductions/Var.v`, `VTmEq_var`); the universes are
  valid types, the decodings of valid codes are valid at the level of
  their universe, the lift of valid codes is valid, and its decoding is
  valid-convertible to that of the code
  (`Validity/Introductions/Universe.v`, `VTyEq_U`, `VTyEq_El`,
  `VTmEq_cLift`, `VTyEq_El_lift`). Related substitutions extended by
  reducibly equal heads, or lifted under a binder, are related by the
  extended context, so substituting valid terms into valid types and
  terms gives valid ones (`Validity/Substitution.v`, `VCtx_scons`,
  `VCtx_up`, `VTyEq_subst1`, `VTmEq_subst1`). ℕ, zero, successor and
  the code `cNat j` are valid, and so is the recursor at valid
  arguments, the type of its successor case being valid when its motive
  is (`Validity/Introductions/Nat.v`, `VTyEq_nat`, `VTmEq_zero`,
  `VTmEq_succ`, `VTmEq_cNat`, `VTyEq_elimSuccHypTy`, `VTmEq_natElim`), and so
  are its β rules (`VTmEq_natElim_zero`, `VTmEq_natElim_succ`). The empty type, its
  code and its eliminator are valid (`Validity/Introductions/Empty.v`,
  `VTyEq_empty`, `VTmEq_cEmpty`, `VTmEq_emptyElim`). The Π type of a
  valid domain and a codomain valid over it is valid, and so are simple
  arrows, applications of valid functions to valid arguments, and the
  code `cProd` of valid codes (`Validity/Introductions/Pi.v`,
  `VTyEq_prod`, `VTyEq_arr`, `VTmEq_app`, `VTmEq_cProd`); as validity
  is not indexed by derivations, no inversion to the domain is needed.
  Abstractions of valid bodies, over types valid-convertible to the
  domain, are valid, and so is β-conversion
  (`Validity/Introductions/Lambda.v`, `VTmEq_lam`, `VTmEq_beta`), and
  so is η (`Validity/Introductions/Eta.v`, `VTmEq_eta`). The Σ type
  of a valid domain and a codomain valid over it is valid, and so are
  the projections of valid terms of a Σ type and the code `cSig` of
  valid codes (`Validity/Introductions/Sigma.v`, `VTyEq_sig`,
  `VTmEq_fst`, `VTmEq_snd`, `VTmEq_cSig`). Pairs of valid components,
  annotated by types valid-convertible to the Σ type's parts as in the
  rule `TermPairCong`, are valid, and so are the β rules of the
  projections (`Validity/Introductions/SigmaPair.v`, `VTmEq_pair`,
  `VTmEq_fst_beta`, `VTmEq_snd_beta`), and so is Σ's η
  (`Validity/Introductions/SigmaEta.v`, `VTmEq_pair_eta`), from
  extensionality of pairs in the relation: reducible terms of a Σ type
  with reducibly equal projections are reducibly equal, so the
  η-expansion of a reducible pair is reducibly equal to it
  (`LogicalRelation/Introductions/SigmaEta.v`, `RedTmEq_sig_ext`,
  `RedTmEq_pair_eta`). The identity type of valid
  endpoints is valid, and so are reflexivity and the code `cId`
  (`Validity/Introductions/Id.v`, `VTyEq_Id`, `VTmEq_refl`,
  `VTmEq_cId`); substituting valid terms into a motive valid over J's
  context gives a valid type, and J and its β rule are valid
  (`Validity/Introductions/IdElim.v`, `VTyEq_idElimMotive_subst`,
  `VTmEq_IdElim`, `VTmEq_IdElim_refl`). The right motive is typed over
  the right context by replacing the last type of a valid context with
  a valid-convertible one, which keeps its relation
  (`Validity/Structural.v`, `VCtx_conv_snoc`), since validity is
  homogeneous in contexts. Types and terms whose substitutions reduce
  to those of valid ones are valid with them (`Validity/Expansion.v`,
  `VTyEq_red_l`, `VTmEq_red_l`), so the computation rules of decoding
  and lifts are valid: the code `cU j k` is valid, the decoding of each
  code is valid-convertible to the type it names
  (`Validity/Introductions/Decoding.v`, `VTmEq_cU`, `VTyEq_El_cU`,
  `VTyEq_El_cNat`, `VTyEq_El_cEmpty`, `VTyEq_El_cProd`,
  `VTyEq_El_cSig`, `VTyEq_El_cId`), and the lift of each code is
  valid-equal to the code of the next universe built from the lifts of
  its parts (`Validity/Introductions/LiftCodes.v`, `VTmEq_cLift_cU`,
  `VTmEq_cLift_cNat`, `VTmEq_cLift_cEmpty`, `VTmEq_cLift_cProd`,
  `VTmEq_cLift_cSig`, `VTmEq_cLift_cId`). D3's fundamental lemma
  assembles these lemmas by one mutual induction on derivations: for
  any instance of the generic typing interface, every well-formed
  context is valid, and every well-formed type, typed term and
  conversion is valid at some level (`Fundamental/Fundamental.v`,
  `Fundamental`). Each case raises the levels of its premises to a
  common one by cumulativity, and terms of a decoding are brought to
  the decoded code's level (`Fundamental/Definitions.v`,
  `VTmEq_El_level`); the cases are `Fundamental/CasesTyping.v`,
  `CasesConv.v`, `CasesConvSigId.v` and `CasesConvCodes.v`. It gives
  Stab's functionality in convertible substitutions (above), and
  injectivity and no-confusion of the type constructors: convertible
  types in weak-head normal form have the same head, universes the
  same level, and Π, Σ and identity types convertible parts, read off
  the relation at any generic instance and stated at the declarative
  one (`TypingProperties/TypeConstructors.v`, `RedTyEq_hd_view`,
  `ty_conv_inj`, `univ_ty_inj`, `prod_ty_inj`, `sig_ty_inj`,
  `id_ty_inj`).
- D3's Norm is weak-head normalization: every well-formed type and
  every well-typed term reduces to a weak-head normal form, and so do
  both sides of a conversion (`TypingProperties/Normalisation.v`,
  `ty_norm`, `tm_norm`, `ty_conv_norm`, `tm_conv_norm`), as
  `inhabited` statements. D1 and D2 read it off the fundamental lemma
  at a second instance of the generic interface whose conversion is
  "both sides normalise"; D3 cannot, since `convty_el` would then need
  the decoding of every normalising term to normalise, and `tEl tZero`
  does not. D3 reads it off the relation at the declarative instance
  instead: each case of the relation gives a typed reduction of either
  side to a weak-head normal form, and typed reduction is untyped
  reduction at every instance (`LogicalRelation/Normalising.v`,
  `LR_norm`, `LR_norm_tm`). The normal forms are then computed in
  `Type`, as D1 and D2 state them: neutrality, weak-head normality and
  one step of reduction are decidable, and a term known to normalise
  is accessible for reduction, by determinism, so recursion on that
  accessibility reaches its normal form
  (`TypingProperties/NormalisationType.v`, `ored_dec`,
  `normalising_type`, `ty_norm_type`, `tm_norm_type`). Deep
  normalization waits for an algorithmic conversion, as in D1 and D2.
- D3's Cons has two parts. Consistency: no neutral term is typed in
  the empty context, by generation, codes' lifts included, so no
  closed term inhabits the empty type
  (`TypingProperties/Consistency.v`, `no_neutral_empty_ctx`,
  `consistency`). Canonicity: every closed term of ℕ is convertible to
  a numeral (`TypingProperties/Canonicity.v`, `nat_canonicity`), as an
  `inhabited` conversion. Both read the relation at the declarative
  instance at `tEmpty` and `tNat`, by its inversion lemmas; unlike D1
  and D2, consistency needs neither normalization nor subject
  reduction, since the relation at `tEmpty` gives a typed neutral.
- D3's Safe is subject reduction: a well-typed term is convertible to
  each term it weak-head reduces to, so typed reduction follows
  untyped reduction, and likewise for types
  (`TypingProperties/SubjectReduction.v`, `subject_reduction`,
  `subject_reduction_type`, with `subject_reduction_one` and
  `subject_reduction_one_type` for one step), as `inhabited`
  statements. As in D1 and D2 the one-step cases invert typing by
  generation and injectivity; the cases of decoding and lifts invert
  the typing of codes, and use injectivity of universes. Unlike D1 and
  D2, the boundary lemmas it needs are escape of the fundamental lemma
  (`TypingProperties/Boundary.v`, `boundary_ty_conv`,
  `boundary_tm_conv`, `boundary_tm`) rather than an induction on
  derivations, since Set-valued boundaries would need Set-valued
  injectivity, which the `Prop` relation cannot give.
- D3's Dec is started, after D1's and D2's route: algorithmic typing
  and typed algorithmic conversion, to be proved sound against the
  declarative judgments and, through an algorithmic instance of the
  generic interface, complete by the fundamental lemma. The judgments
  are present (`AlgorithmicJudgments.v`, `AlgorithmicInstances.v`,
  `AlgorithmicExamples.v`): D2's, with each universe `U l` compared by
  its level, the decoding of a neutral code a neutral type compared by
  its code, codes compared by their formers at their universe and
  lifts of neutral codes as neutrals, and inference giving a code the
  universe of its level and a lift the next. A reduced conversion of
  decodings asks that both be weak-head neutral, so a decoding of a
  lift is first reduced. The judgments are stable under weakening,
  inference and neutral conversion output unique types, and
  conversion of codes at a universe gives conversion of their
  decodings, by induction on lifts for neutral codes
  (`Algorithmic/ConvProperties.v`, `algo_conv_tm_el`;
  `Algorithmic/ConvWeakening.v`, `algo_conv_wk`;
  `Algorithmic/TypingWeakening.v`, `algo_typing_wk`,
  `algo_typing_det`). Algorithmic conversion between well-typed sides
  is sound (`Algorithmic/ConvSoundness.v`, `algo_conv_sound`,
  `algo_conv_sound_ty`, `algo_conv_sound_tm`), as `inhabited`
  statements, by one induction rather than D2's Type-valued bundled
  invariants: a neutral's inferred type is convertible to its given
  types by uniqueness of types (`TypingProperties/TypeUniqueness.v`,
  `type_uniq`), which holds since D3's universes are cumulative by
  lifts, not subsumption, so D3 needs no structural neutral
  conversion. Algorithmic typing is sound in the same way, over any
  conversion sound between well-formed types: in a well-formed
  context an algorithmically well-formed type is well-formed, an
  inferred type types its term and is convertible to its other types,
  and a checked term has its type (`Algorithmic/TypingSoundness.v`,
  `algo_typing_sound_generic`, `algo_typing_sound`,
  `algo_infer_unique`, `algo_context_sound`). Algorithmic conversion
  is stable under a change of context and type to convertible ones,
  its neutral output type changing to a convertible one
  (`Algorithmic/ConvConv.v`, `algo_conv_conv`). The premises are
  `inhabited` declarative facts, so the algorithmic derivation is
  computed by decisions (`Algorithmic/ConvConvBasics.v`): a variable's
  type by deciding `in_ctx`, the weak-head normal form of a new type by
  `normalising_type`, and its head by `ty_conv_inj`. Algorithmic
  conversion is symmetric across convertible contexts, the same way
  (`Algorithmic/ConvSymmetry.v`, `algo_conv_sym`, with a change of
  the type of a term conversion, `algo_conv_retype`), and transitive
  between well-typed terms of one context, a second derivation over
  another context or at another type first moved by `algo_conv_conv`
  (`Algorithmic/ConvTransitivity.v`, `algo_conv_trans`). The
  intermediate tag `ai` has declarative typing and reduction and
  algorithmic conversion between declaratively well-typed sides
  (`Algorithmic/IntermediateData.v`), one tag where D2 has two, and its
  conversions of types and terms have the properties the generic
  interface asks (`Algorithmic/IntermediateConv.v`,
  `ConvTypeIntProperties`, `ConvTermIntProperties`). Its neutral,
  typing and reduction fields, the instance, completeness and the
  decision procedures remain, so the cell stays `absent`.
- D4's Spec is D3's judgments over a context that begins with
  `axioms n` (`MLTTUnivalence/Axioms.v`, `D4Context`): univalence and
  propositional resizing for each level up to `n`, as closed types of
  D3 (decided 2026-10-19 by the batch that wrote them). A context is
  finite, so it assumes the axioms up to a level, not at every level.
  Univalence at `U l` is `Π (A : U l), isContr (Σ (B : U l), El A ≃
  El B)`, which the fundamental theorem of identity types (HoTT book,
  Theorem 5.8.4) makes equivalent to the statement that the map from
  identities to equivalences is an equivalence, and needs no term for
  that map. Resizing is `Π (P : U (S l)), isProp (El P) → Σ (Q : U l),
  El Q ≃ El P`. Equivalences are maps with contractible fibres. The
  axioms are well formed at every instance of the generic interface
  (`AxiomsTyping.v`, `wft_UA`, `wft_Resize`, `wfc_axioms`), and
  `Examples.v` takes the centre of contraction that univalence gives at
  the code of ℕ (`ty_ua_center`).
- D4's Stab, Safe and Norm are D3's: D4's judgments are D3's, so
  D3's theorems apply to them unchanged. D3's `typing_wk` gives
  stability under well-formed weakenings (`Examples.v`,
  `ty_ua_center_wk`), and D3's `typing_subst` and `typing_subst1`
  stability under substitution: univalence at a local code of `U 0`,
  instantiated at the code of ℕ, is univalence at the code of ℕ
  (`Metatheory.v`, `ty_ua_center_subst`). The axioms stay available:
  in every well-formed context of D4, univalence and resizing at each
  level up to its bound are variables of their types (`Weakening.v`,
  `ty_ua_axiom`, `ty_resize_axiom`). Safe is D3's
  `subject_reduction`: a β-redex around univalence reduces to the
  centre of contraction, typed at each step (`red_ua_redex`). Norm is
  D3's weak-head normalization (`norm_ua_center`); the centre is
  already weak-head normal, but neutral, stuck on the variable of
  univalence (`whne_ua_center`).
- D4's Dec carries over from D3 once D3 has it, because univalence and
  resizing are variables in the context, and assumptions in the context
  do not change those proofs. D4's Cons is different: D3's consistency
  and canonicity are about the empty context, while D4's terms live
  after the axioms and can be stuck on one, as the centre above is;
  consistency with univalence needs a model, so it stays `absent`
  unless someone formalizes one.
- D5's Spec is D3's, restated in `MLTTTarget/` (ledger section
  MLTTTarget) with unit, booleans and binary sums, over D4's context of
  axioms: D4's axioms and contexts, restated over D5's terms
  (`Axioms.v`, `D5Context`, and `AxiomsTyping.v`), with
  univalence taken at the code of a sum (`ExamplesAxioms.v`,
  `ty_ua_center_sum`). The new formers were decided on 2026-10-19 by
  the batch that wrote them. Unit `tUnit` has the element `tTt` and η:
  any two terms of unit are convertible (`TermUnitEta`), so it needs no
  eliminator, as the nullary Σ. Booleans `tBool` have `tTrue`, `tFalse`
  and the eliminator `tBoolElim P ht hf b`, with its motive over
  `tBool`. Sums `tSum A B` have `tInl A B a`, `tInr A B b` and the
  eliminator `tSumElim A B P hl hr s`, whose branches bind the
  injected value; injections and the eliminator carry `A` and `B`, as
  LogRel-Coq's pairs and J carry their types. Each has a code in every
  universe (`cUnit l`, `cBool l`, `cSum a b`), decoded and lifted as
  D3's codes are. The eliminators compute by weak-head reduction and by
  conversion rules, and reduction stays deterministic (`ored_det`).
  Examples cover each new rule, including a type defined by cases on a
  boolean through codes (`ExamplesUnitBoolSum.v`, `wf_large_elim`).
- D5's Stab is partial, as D3's: every declarative judgment is stable
  under well-formed weakenings (`TypingProperties/DeclarativeProperties.v`,
  `typing_wk`), with the cases of booleans and sums in
  `TypingProperties/WeakeningCasesSum.v`. The generic interface
  (`Generic*.v`) and the weak declarative instance
  (`TypingProperties/WeakDeclarativeInstance.v`) are D3's with fields
  for unit (its type, `tTt` and η), booleans and sums (their types,
  introductions, eliminators, neutral eliminations and reductions) and
  their codes. As in D4, the axioms stay variables of their types in
  every well-formed context of D5 (`AxiomsWeakening.v`, `ty_ua_axiom`,
  `ty_resize_axiom`). Stability under substitution can follow D3's
  proof by induction on derivations
  (`MLTTUniverses/TypingProperties/Substitution.v`).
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
| C1. Cartesian cubical type theory without universes: the interval, face formulas, path types, coercion and homogeneous composition, Π, Σ and a base type (ℕ or booleans) | absent | absent | absent | absent | absent | n/a | absent |
| C2. C1 with Glue types, so that univalence holds as a theorem | absent | absent | absent | absent | absent | n/a | absent |
| C3. C2 with the circle, the first higher inductive type | absent | absent | absent | absent | absent | n/a | absent |
| C4. C3 with a cumulative hierarchy of Tarski universes with lifts, as in D3, built the McTT way | absent | absent | absent | absent | absent | n/a | absent |

- The branch does not depend on D3. D3's startable cells come before
  it, but it does not wait for all of D3. The first cells are C1's
  Spec, Stab and Safe; then C1's Cons, as canonicity by a computability
  argument in the style of Huber ("Canonicity for Cubical Type Theory",
  arXiv 1607.04156, JAR).
- C1's Norm follows Sterling and Angiuli ("Normalization for Cubical
  Type Theory", LICS 2021, arXiv 2101.11479), which proves
  normalization for Cartesian cubical type theory with Π, Σ, paths,
  Glue and the circle, with decidable equality and injectivity of type
  constructors as corollaries, by a cubical extension of synthetic Tait
  computability; the paper does not describe universes. It is research
  here, and waits on the experiment "Cubical normalization" below.
- C2 states univalence without universes, as Sterling and Angiuli do.
  C4's universes are Tarski with lifts, as D3's, and Prop-valued in the
  proof, as decided for D3 (backlog, 2026-10-19).
- Later candidate: Swan's identity type (arXiv 1808.00915), so that J
  computes judgmentally, and a translation of D4 into C4 that reads
  D4's univalence variable as C4's theorem. Swan's identity types are
  said to need the face formulas to form a dominance, which De Morgan
  cubical sets lack; whether Cartesian cubical sets have it is to be
  checked. Cohen, Coquand, Huber and Mörtberg (arXiv 1611.02108) treat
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
  attempted.

## Coherence defects

A defect is a notion stated twice within one system, a
cell whose state is wrong, or any other finding of a review
(`docs/process/reviewing.md`), recorded with the files involved, what
fixing it gains, what builds on it, and a fix sized to one batch. When two systems state the same notion
differently, that is not a defect: it is how variants compare
techniques.

- `LibLogRel/LogRelSymmetry.v` is 395 lines, over the line guideline,
  and splits by subject as its siblings already do: irrelevance and
  transitivity keep their Σ and identity-type cases in
  `LogRelIrrelevanceSigId.v` and `LogRelTransitivityLemmasSigId.v`,
  but symmetry keeps its sections `SymΣ` and `SymId` beside Π, neutral
  types and natural numbers. Fixing it gives the three properties one
  layout and brings the file under the guideline. D2's and D2-W's
  `LogicalRelation/SymmetryLemmas.v` re-export the file, and every
  later property of their logical relation imports it. Fix: move
  `SymΣ` and `SymId`, with the section context they need, into
  `LibLogRel/LogRelSymmetrySigId.v`, imported by `LogRelSymmetry.v`,
  which keeps `symLR_rec`, `symLR0` and `symLR`; add its ledger row.
- The Ltac2 module `HoistLetIn` (`hoist_let_in` and its helper)
  mentions no terms but is stated three times, at the end of
  `Validity/ValidityTacticsMore.v` in `MLTT`, `MLTTSigmaId` and
  `MLTTSigmaId_WeakJ`, and is not in `LibLogRel`. D2's and D2-W's
  `Fundamental/CasesSig.v` and `CasesId.v` use it. Fixing it states the
  tactic once and leaves the three files their validity examples alone.
  Fix: move the module to `LibLogRel/HoistLetIn.v`, which imports only
  Ltac2, and have the three files re-export it (or the four users
  import it); add its ledger row.
- Eleven `LibLogRel` headers do not match their files. Ten import
  `LibLogRel.NotationsLogRel` and do not name it among their
  dependencies, since the range "LibLogRel.LogRelPrelude to
  LibLogRel.LogRelInduction" starts after it: `LogRelEscape.v`,
  `LogRelInversion.v`, `LogRelIrrelevance.v`, `LogRelReduction.v`,
  `LogRelReductionLemmas.v`, `LogRelSymmetry.v`,
  `LogRelTransitivity.v`, `LogRelTransitivityConsequences.v`,
  `LogRelTransitivityLemmas.v` and `LogRelTransitivityLemmasSigId.v`.
  `TermFormerLaws.v` says that each system built from LogRel-Coq with
  natural numbers and identity types gives an instance, but D3 and D5
  have both and give none; only D2 and D2-W do. Fixing it keeps the
  headers a true record of the files (`docs/standards/file-layout.md`).
  Fix: name `NotationsLogRel` in the ten headers, and say D2 and D2-W
  in `TermFormerLaws.v`'s; changes no `.v` statement.
- `LibLogRel` states two equations twice and keeps two needless
  hypotheses. `Syntax/WeakeningSubstLemmas.v`'s `shift_subst1`
  (`B⟨↑⟩[a..] = B`) is `Syntax/SubstLemmas.v`'s `shift_one_eq` with
  implicit arguments, and `SubstLemmas.v`'s `subst_rel`
  (`t[ids] = t`) is the field `subst_ids` of `SubstitutionLaws`, both
  proved again by `subst_pointwise`. `LogRelTransitivityLemmas.v`
  imports `TermFormerLaws` and takes `` `{!TermFormerLaws whne} `` as
  a section hypothesis that none of its proofs uses (its fields are
  used in `LogRelTransitivity.v` and `LogRelTransitivityLemmasSigId.v`).
  `LogRelEscape.v`'s `escapeConv` takes the same hypothesis
  `[Γ ||-<l> A ≅ B]` twice, a remnant of LogRel-Coq's statement with
  the relation as an index, and nothing uses it (D1's
  `LogicalRelation/Escape.v` has the same copy). Fixing it states each
  equation once and drops a dependency. The systems name
  `shift_subst1`, `shift_one_eq` and `subst_rel` by abbreviations and
  use them about ninety times, so the names stay. Fix: prove
  `shift_subst1` by `shift_one_eq` and `subst_rel` by `subst_ids`;
  remove the unused hypothesis and import; drop `escapeConv`'s first
  argument in both copies.
- D1 proves again nine lemmas that `LibLogRel` states for any system
  with its base classes, which D1 instantiates:
  `MLTT/GenericConsequences.v`'s `redtywf_wk`, `redtywf_term`,
  `redtmwf_wk`, `redtmwf_conv`, `convty_wfexp` and `convtm_wfexp`
  (`LibLogRel/SigIdGenericConsequences.v`, whose statements of these
  need only `WfTypeBaseProperties`, `RedTypeProperties` and the other
  base classes, despite the file's name), `MLTT/GenericDerived.v`'s
  `wft_wk1` (`LibLogRel/SigIdGenericDerived.v`), and
  `MLTT/LogicalRelation/Reduction.v`'s `red_redtywf_trans` and
  `red_redtmwf_trans` (`LibLogRel/LogRelReductionLemmas.v`). None is a
  headline theorem. Fixing it states each lemma once and extends the
  deduplication to D1, whose logical relation and checker use them.
  Fix: replace D1's proofs by abbreviations of the library's lemmas,
  as D2's `GenericConsequences.v` names them, importing the library
  files by name (`Require`, not `Import`, where a name would be
  shadowed).
