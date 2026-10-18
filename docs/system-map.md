# System map

The systems Loquat intends to cover, and the state of each property for
each one. Work is chosen from this map (`docs/process/selecting-work.md`);
a batch that lands updates the state it changed.

**States.** `present`: proved, closed, listed in `audit/Assumptions.v`.
`partial`: proved for a fragment, or with a `TODO: stuck` stub; the
note says which. `absent`: not started. `n/a`: the property does not
apply to the system.

**Properties.** The columns are the shared vocabulary of
[`vision.md`](vision.md); the Layer column says where such a proof
usually sits, not how it must be done.

| Column | Property | Layer |
| --- | --- | --- |
| Spec | Syntax, typing and reduction or equality, with examples | 1 |
| Stab | Typing stable under renaming and substitution | 2 |
| Safe | Preservation (or subject reduction) and progress | 2 |
| Norm | Normalization: weak, strong, or by evaluation, as noted | 3 |
| Cons | Consistency or canonicity | 3 |
| Bound | Soundness of the system's resource, cost or error bound | 3 |
| Dec | Decidable type checking, by a checker proved sound and complete | 4 |

## 1. Simple types

The baseline: each property in its simplest form.

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| STLC with booleans (`STLC/`) | present | present | present | present (weak, CBV, Tait) | present (canonicity) | n/a | present |
| STLC with products, sums and natural numbers (System T, `SystemT/`) | present | present | present | absent | absent | n/a | absent |

Notes. STLC also proves determinism of call-by-value reduction and
uniqueness of types. Its Dec is a synthesis-and-check function proved
sound and complete (`Checker.v`); its Cons is canonicity for booleans,
with abstractions as the canonical forms at function type.
SystemT's recursor `nrec z s n` takes its step function as a term of
type `TArr TNat (TArr A A)`, and the injections carry the other
summand's type, so every term synthesizes a type. Its Cons will be
canonicity for natural numbers: closed terms of type `TNat` evaluate
to numerals.

## 2. Polymorphism

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| System F | absent | absent | absent | absent | absent | n/a | n/a |

Notes. Normalization uses Girard's reducibility candidates, the first
logical relation in the map that quantifies over relations. Type
checking for Curry-style System F is undecidable (Wells 1999); the
Church-style system checks trivially, so Dec is marked `n/a`.

## 3. Substructural and graded systems

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Linear λ-calculus | absent | absent | absent | absent | n/a | absent | absent |
| Graded λ-calculus over a semiring of grades | absent | absent | absent | absent | n/a | absent | absent |
| Fuzz-style sensitivity types | absent | absent | absent | absent | n/a | absent | absent |
| NumFuzz-style rounding-error types | absent | absent | absent | absent | n/a | absent | absent |

Notes.
- Bound is the resource property. For the linear and graded calculi,
  each variable is used as its grade says. For Fuzz, functions are as
  sensitive as their types say (metric preservation). For NumFuzz,
  floating-point results lie within the typed error of the exact ones.
- The graded calculus takes the grade semiring as a parameter, so the
  linear, affine and counting systems are instances of one proof.
- The NumFuzz row needs a floating-point model. Adding one is a new
  dependency, Flocq, and goes through the license gate first.
- A literature search on 2026-10-17 found no mechanized soundness
  proof of Fuzz or NumFuzz, so these rows are planned as new
  mechanizations of the published paper proofs. A mechanization found
  later would be adapted or followed instead.

## 4. Cost

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| λ-calculus with a cost monad and step counting | absent | absent | absent | absent | n/a | absent | n/a |
| Amortized resource analysis, linear potential | absent | absent | absent | absent | n/a | absent | absent |

Notes. The first row's Bound: the counted cost bounds the number of
steps the operational semantics takes. The second follows Hoffmann's
type system, with potentials attached to types. Work and span bounds
for parallel evaluation are a later column of the same rows.

## 5. Communication

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Binary session types | absent | absent | absent | n/a | n/a | absent | absent |

Notes. Bound is deadlock freedom. This section starts with the binary
case because the multiparty theory is harder to get right: Scalas and
Yoshida report flaws in the classic multiparty safety proofs, and
Tirore, Bengtson and Carbone mechanize subject reduction for a revised
theory (`literature.md`).

## 6. Dependent types, toward the target

Each rung adds to the one before. The equality judgment is typed and
includes η from the first rung on (`vision.md`).

| System | Spec | Stab | Safe | Norm | Cons | Bound | Dec |
| --- | --- | --- | --- | --- | --- | --- | --- |
| D1. MLTT core: Π with η, one universe, natural numbers, empty type | absent | absent | absent | absent | absent | n/a | absent |
| D2. D1 with Σ (with η) and identity types | absent | absent | absent | absent | absent | n/a | absent |
| D3. D2 with a countable hierarchy of Tarski universes and lifts | absent | absent | absent | absent | absent | n/a | absent |
| D4. D3 with univalence and resizing as context variables | absent | absent | absent | absent | absent | n/a | absent |
| D5. The target: D4 with judgmental J and the small types it needs | absent | absent | absent | absent | absent | n/a | absent |

Notes.
- LogRel-Coq already proves these properties for a theory close to D1
  and D2, and adapting it is the expected route (`vision.md`). In D1 and
  D2, Safe means subject reduction, derived from the logical relation
  as LogRel-Coq derives it.
- D3 is where the universe encoding is decided: a level-indexed logical
  relation built by well-founded recursion, as `graded-type-theory`
  builds one.
- D4's Norm and Dec carry over from D3 with univalence as a variable
  (axioms in context do not change the proofs). Its Cons cannot be
  proved this way: consistency with univalence needs a model, so D4's
  Cons stays `absent` unless a model is formalized.
- D5's judgmental J is the open design point. Whether D5 is
  conservative over D4 is a research question: no development found so
  far proves it.

## Experiments

Comparisons of technique, each run as variants of a system (separate
directories) and written up in `docs/experiments/`. A line names the
question and the decision it informs; those that inform an upcoming
decision are taken before the work that depends on them
(`docs/process/selecting-work.md`).

- **Binder representation for the dependent ladder.** STLC or System T
  in locally nameless or scope-indexed form, beside the de Bruijn
  versions, before D1 starts. Informs which representation D1 uses, or
  whether D1 simply keeps the adapted source's.
- **Normalization proof technique.** STLC by normalization by evaluation
  beside the existing Tait proof. Informs how D1 to D3 prove
  normalization (logical relation or evaluation model).
- **Intrinsically typed syntax.** STLC with terms indexed by their type.
  Informs whether any later non-dependent system should use it.
- **Typed against untyped conversion.** A small dependent system both
  ways, if D1's adaptation leaves the question open. Informs D3 to D5.

## Coherence defects

None yet. A defect is a place within one system where a notion is
stated twice, or an error in a cell's state. Different systems stating
the same notion differently is not a defect; that is how variants
compare techniques.
