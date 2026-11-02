# Uniqueness of (a′)'s normal forms on C2-Plain

The experiment of the map's "Experiments" section of that name, started
2026-11-01 under the reversible-decision rule (decisions.md,
2026-11-01), after the verdict of
[plainness-soundness.md](plainness-soundness.md), and run in four
batches, (r1) to (r4), on 2026-11-01.

## Question

Are two terms, or two types, related to one normal form of (a′) on
C2-Plain judgmentally equal (NfOf.v's `nf_of` and `nfty_of`)? A normal
Glue type relates its partial type as a system of types over its faces,
and the open terms of its equivalence as systems in a context extended
by that partial type, so two Glue types with one normal type have open
terms related in two contexts whose last types are equal only at the
faces. With soundness and completeness, uniqueness decides C2-Plain's
judgmental equality. If unique, lifting plainness in C2 by (a′) goes on
to the clause of `com` at Glue types, its last untested half; if not,
or not provable within the budget, the question goes back to option
(d) of the decision of 2026-10-23 (compare `if` motives by the decision
of type equality), or `nf_of` is changed so that its systems determine
their terms.

## Variants

One directory, `theories/CartesianGlue_Plain/` (C2-Plain), whose
specification, normalization by (a′), completeness and soundness
[lifting-plainness.md](lifting-plainness.md) and
[plainness-soundness.md](plainness-soundness.md) describe. The
experiment added:

- (r1) equality from a system's faces: a term equals its instance by a
  unifier its cofibrations entail, judgments at such an instance carried
  back, and two terms, or types, equal at the instance of each face of
  a system equal under its cofibration (`DimConv.v`, `CtxConv.v`,
  `SysFaces.v`; the faces' unifier lemmas once for the interval in
  `CartesianInterval/FaceSystems.v`);
- (r2) inversion of the normal-form relation by the head of the normal
  form, a normal Glue type inverting to its parts' systems
  (`NfOfInv.v`), and its closure under conversion of the context, a
  system's context converted only at its faces (`NfOfCtx.v`);
- (r3) uniqueness: two terms with a normal form in common at one type
  are equal, two with a neutral normal form in common have equal types,
  and two types with one normal type are equal (`NfOfUnique.v`'s
  `nf_of_unique_all`);
- (r4) the decision of judgmental equality of terms and of types under
  no cofibration hypotheses, by comparing normal forms found by a
  search over fuels (`Decision.v`'s `tm_eq_dec`, `ty_eq_dec`).

## Measures

Lines, `wc -l`, 1,058 in new files, and about 60 of general lemmas
added to C2-Plain's `Inversion.v`, `Presupposition.v`, `Stability.v`
and `NfOfRen.v`:

- (r1), 391: `DimConv.v`, `CtxConv.v`, `SysFaces.v`, `FaceSystems.v`.
- (r2), 322: `NfOfInv.v`, `NfOfCtx.v`.
- (r3), 230: `NfOfUnique.v`.
- (r4), 115: `Decision.v`.

C2's files of these subjects (`DimConv.v`, `CtxConv.v`, `SysFaces.v`,
`NfOfInv.v`, `NfOfCtx.v`, `NfOfUnique.v`, `Decision.v`) count 994
lines, for Π, Σ, paths and Kan composition besides, for plain terms
only, and with types decided by inversion (`TypeDecision.v`) rather
than by their normal forms.

Effort: four batches, within the budget, all on 2026-11-01. No proof
was left stuck, and the plan needed no re-split. Most of the proofs
followed C2's, case for case; the new case, two Glue types with one
normal type, took one interactive session.

## What broke or surprised

- Two Glue types with one normal type are equal part by part: their
  partial types are equal at each face, so under the cofibration
  (`ty_eq_faces`); the second type's open terms move into the first's
  context by that equality at the faces alone (`nfsys_of_binder`), and
  are then equal at each face, so under the cofibration
  (`tm_eq_faces`). No injectivity of Glue types is needed there, only
  at a `glue` and a neutral `unglue`, as in C2.
- A system's closure under conversion of the context asks the contexts
  to agree only at its faces' unifiers (`faces_sub`), as its closure
  under renaming asked them to be well formed only there.
- Types are decided by their normal forms, since (a′)'s normal Glue
  types keep their parts; C2, whose readback writes placeholders in
  them, decides types by inversion instead.
- The standards check found `ne_head` stated in `GluingIf.v` and in the
  new `NfOfInv.v`; `GluingIf.v` now takes it from `NfOfInv.v`.

## Verdict

(a′)'s normal forms are unique up to judgmental equality on C2-Plain's
fragment, Glue types included, so with its soundness and completeness
(a′) decides C2-Plain's judgmental equality of terms and of types, with
no plainness. The decision selects going on by (a′): the next step of
lifting plainness in C2 is the clause of `com` at Glue types, its last
untested half. Confidence is moderate. The result does not show:

- Kan composition, whose case at Glue types reads the whole
  equivalence;
- Π, Σ and paths, where C2's normal forms of those formers meet (a′)'s
  Glue types, and where the open terms of an equivalence are not a
  pair of terms of the Glue type;
- universes and codes (C4), the circle (C3) and the checker.

A failure of the clause of `com` at Glue types would send the question
back to option (d).
