# Binder representation

## Question

Does indexing terms by their scope, so that an ill-scoped term cannot
be written, make the metatheory of a simple system cheaper or easier
to read than unscoped de Bruijn indices? The answer informs whether D1
keeps the representation of the development it adapts, LogRel-Coq's
unscoped de Bruijn terms, or uses another.

## Variants

- `theories/STLC/`: terms `tm` with indices in `nat`, contexts as
  lists, and parallel substitutions `nat -> tm`.
- `theories/STLC_Scoped/`: terms `tm n` whose variables are the
  elements of `fin n`, defined by recursion on `n` as `option`s, so
  that no dependent pattern matching is needed. Contexts are functions
  `fin n -> ty` and substitutions are functions `fin m -> tm n`.
  Reduction is defined on `tm 0`.

Both prove Spec, Stab, Safe, Norm (weak, call-by-value, Tait) and Cons
(canonicity), determinism of reduction, uniqueness of types, and a
sound and complete synthesizing checker. The statements match, except
that `STLC_Scoped` states typing in a context of a given scope and
closed terms in `empty : ctx 0`. A locally nameless variant was not
built.

## Measures

Line counts are `wc -l` on 2026-10-18 and include each file's header.

| Part | `STLC` | `STLC_Scoped` |
| --- | --- | --- |
| Specification and safety | 266: `Syntax.v`, `Typing.v`, `Safety.v` | 318: `Syntax.v`, `Typing.v`, `Safety.v` |
| Binder lemmas | 176: `Substitution.v`, `Sigma.v` | 151: `Substitution.v`, `Sigma.v` |
| Determinism, normalization, canonicity | 283: `Determinism.v`, `Normalization.v`, `Canonicity.v` | 289: `Determinism.v`, `Normalization.v`, `Canonicity.v` |
| Checker | 129: `Checker.v` | 132: `Checker.v` |
| Total | 854 | 890 |

The specification is longer because of `fin`, `scons` over any
codomain, the `Arguments` declarations that make the scope implicit,
and longer headers. The binder lemmas are shorter because
`Substitution.v` loses the closedness lemmas (`typed_subst_fix`,
`closed_subst`).

**Proof effort.** `STLC` was part of the bring-up batch. `STLC_Scoped`
took three batches: Spec to Safe, Norm with Cons, and Dec. No proof got
stuck. In the second and third batches every file compiled at its first
attempt, most of them copied from `STLC` with the scope added to the
statements and to the binder patterns of `induction ... as`.

**Readability.** The typing rules are TAPL's, with the context
extended by `scons A G` instead of `A :: G`. The variable rule has no
lookup premise that can fail: `G x = A`. Statements carry an implicit
scope `{n}`, and the induction patterns name it in every case, which
adds noise but no reasoning.

## What broke or surprised

- **Closedness for free.** A closing substitution has type
  `fin n -> tm 0`, so `R_subst` in `Normalization.v` is one line with
  no closedness conjunct, and `subst1_up` needs no closedness
  hypothesis: shifting a closed term and substituting back is
  `subst_id`. `STLC` needs `closed_subst`, proved from typing, at both
  places. The identity `var : fin 0 -> tm 0` closes a closed term, so
  normalization needs no dummy substitution.
- **Progress by induction on the term.** A closed variable is an
  element of `Empty_set`, so `progress` is a structural recursion on
  the closed term instead of an induction on a typing derivation in
  the empty list context.
- **No inversion trouble.** The scope and context are non-uniform
  parameters of `tm` and `has_type`, so `inversion` behaves as in
  `STLC`, with no equalities between scopes. This differs from
  `STLC_Intrinsic`, where inverting reduction left equalities of
  dependent pairs.
- **The typing conjunct stays.** Typing is a separate judgment, so the
  logical relation keeps it, and the backward-closure lemmas keep
  their typing premise, unlike `STLC_Intrinsic`.
- **Automation unchanged.** `f_equal; auto` and `econstructor; eauto`
  closed the same goals as in `STLC`; the σ-laws needed the scopes
  quantified in their statements so that the induction hypotheses are
  general enough.

## Verdict

For a simply typed system the two representations cost about the same:
scope indexing adds about 50 lines of specification and removes the
closedness lemmas and side conditions from the semantic proofs. Proofs
transfer from `STLC` nearly line by line.

For D1, keep LogRel-Coq's unscoped de Bruijn terms. The gain here is
small, and adapting LogRel-Coq to scoped terms would change every file
that mentions a term or a context, against the guidance that an adapted
development keeps its representation
(`docs/standards/binders.md`). In a dependent theory the scope would
also index types, so the closedness conditions it removes would be
replaced by scope arithmetic in weakening of types. Confidence is
moderate, since the evidence is one small system. A dependent variant
in which scope bookkeeping stayed as light as here, or a D1 proof that
spends much effort on closedness, would change the verdict.
