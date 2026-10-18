# Intrinsically typed syntax

## Question

Does indexing terms by their context and type, so that only well-typed
terms exist, make the metatheory of a simple system cheaper or easier
to read than a separate typing judgment? The answer informs whether a
later non-dependent system should use intrinsic syntax, starting with
System F, the next system in the map.

## Variants

- `theories/STLC/`: de Bruijn terms with a typing judgment
  `has_type`, the extrinsic version.
- `theories/STLC_Intrinsic/`: terms `tm G A` indexed by context and
  type. A variable of type `A` in `G` has type `idx G A`, defined by
  recursion on `G`, not as an inductive family.

Both prove Spec, Stab, Safe, Norm (weak, call-by-value, Tait) and Cons
(canonicity), plus determinism of reduction, and both have a sound and
complete Dec. The variants differ in what three of those properties
state:

- Stab: `STLC` proves `typing_ren` and `typing_subst`. In
  `STLC_Intrinsic` they hold by the types of `ren` and `subst`.
- Safe: `STLC` proves `preservation`. In `STLC_Intrinsic` `step`
  relates two terms of one type, so preservation is the type of `step`
  and only `progress` is proved.
- Dec: `STLC` decides `has_type G t A` for a term `t`. `STLC_Intrinsic`
  has no terms without types, so its checker elaborates an untyped term
  `raw` with annotations into a typed term. Soundness says the result
  erases to the input. Completeness says every typed term is the
  elaboration of its erasure.

## Measures

Line counts are `wc -l` on 2026-10-18 and include each file's header.

| Part | `STLC` | `STLC_Intrinsic` |
| --- | --- | --- |
| Specification and safety | 266: `Syntax.v`, `Typing.v`, `Safety.v` | 270: `Syntax.v`, `Safety.v` |
| Binder lemmas | 176: `Substitution.v`, `Sigma.v` | 95: `Sigma.v` |
| Determinism, normalization, canonicity | 283: `Determinism.v`, `Normalization.v`, `Canonicity.v` | 259: `Determinism.v`, `Normalization.v`, `Canonicity.v` |
| Checker | 129: `Checker.v` | 235: `Checker.v` |
| Total | 854 | 859 |

**Proof effort.** `STLC` was part of the bring-up batch. `STLC_Intrinsic`
took three batches in one session, one each for Spec to Safe, Norm with
Cons, and Dec. No proof got stuck. Most first attempts compiled, and the
failures are the ones listed under the next heading.

**Readability.** The constructors of `tm` are the typing rules of TAPL
figure 9-1, so the rules are visible, but with the subject term left
out. The variable rule is hidden in `idx`, whose definition by
recursion on the context is less familiar than a membership judgment.
Abstractions carry their domain in their type, not in the term. The
reduction rules read like those of `STLC`, with type arguments in
their binders.

## What broke or surprised

- **Fewer side conditions in the semantics.** The logical relation
  `R A` is a predicate on `tm [] A`, so it has no typing conjunct, and
  a closed substitution is closed by its type, so `R_subst` has no
  closedness condition. `subst1_up` needs no closedness hypothesis
  either, and the backward-closure lemmas need no typing premise.
- **Canonical forms without inversion.** `canonical_forms` is an
  induction on the value derivation into a predicate computed from the
  type. No term is inverted.
- **Inversion on reduction needs decidable equality of types.**
  Inverting `step` between indexed terms leaves equalities of
  dependent pairs. `Determinism.v` removes them with
  `inj_pair2_eq_dec` and `ty_eq_dec`, which use no axiom. A type of
  types without decidable equality would need the axiom K here.
- **Rewriting under dependent composites.** The σ-laws state their
  composite substitution with a dependent type that `rewrite` could not
  infer. Each proof instead applies the pointwise lemma and lets
  unification find the composite (`etransitivity`).
- **The checker is bigger.** Elaboration needs its own untyped syntax,
  erasure, variable lookup and a cast between equal types, whose
  correctness uses `UIP_dec`. Nested matches on dependent pairs did not
  reduce until each scrutinee was destructed in order.
- **Variables as a function on the context.** Defining `idx` by
  recursion on the context made renaming, lifting and substitution
  ordinary matches on a sum, with no dependent pattern matching or
  Equations. The only transport is in `scons`, and destructing the
  equality proof removes it.

## Verdict

For a simply typed system the two variants cost about the same in
total. Intrinsic syntax removes the stability and preservation lemmas
and shortens the semantic proofs. It costs more in inversion and in the
checker, and the typing rules are less readable. Neither variant is
clearly better here.

For System F, keep the extrinsic presentation. Its terms would be
indexed by a type context and by types that contain type variables, so
every type application transports along a type-substitution lemma. The
transports in this experiment were cheap only because type equality
never involved substitution. Benton, Hur, Kennedy and McBride (JAR
2012) report the extra machinery that System F needs. Confidence is
moderate, since the evidence is one small system. An intrinsic System F
variant whose type-substitution transports stayed contained would
change the verdict.
