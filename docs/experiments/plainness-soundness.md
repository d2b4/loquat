# Soundness of (a′) on C2-Plain

The experiment of the map's "Experiments" section of that name, started
2026-11-01 under the reversible-decision rule (decisions.md,
2026-11-01), after the verdict of
[lifting-plainness.md](lifting-plainness.md), and run in six batches,
(q1) to (q6), on 2026-11-01.

## Question

Is (a′)'s readback sound on C2-Plain: is every typed term, and every
well-formed type, without cofibration hypotheses related to the normal
form it reads back to, where a normal Glue type carries its `T` and
both open terms of its equivalence as systems over the faces of its
cofibration? If sound, a plan lifting plainness in C2 by (a′) goes on
to its other untested half, the clause of `com` at Glue types; if not,
or not provable within the budget, the question goes back to option
(d) of the decision of 2026-10-23 (compare `if` motives by the decision
of type equality), or plainness is recorded as a boundary of the
cubical branch.

## Variants

One directory, `theories/CartesianGlue_Plain/` (C2-Plain), whose
specification, evaluation, both readbacks and completeness of (a′)
[lifting-plainness.md](lifting-plainness.md) describes. The experiment
added:

- substitution of terms and its functionality, presupposition, and
  inversion of typing (`Substitution.v`, `Functionality.v`,
  `Inversion.v`, `Presupposition.v`);
- normal forms as a relation whose Glue types keep their parts as
  systems over the faces, typed and closed under renaming (`NfOf.v`,
  `NfOfRen.v`);
- a gluing relation between terms and values, by recursion on the
  syntactic type, closed under equality and renaming, with glued
  types, reflection and reification of terms and of types with Glue
  parts (`Injectivity.v`, `Gluing.v`, `GluingConv.v`,
  `GluingRenaming.v`, `GluingTypes.v`, `GluingReflection.v`,
  `GluingReifyTy.v`);
- glued substitutions, the glued semantic judgments and the
  fundamental lemma at every `if` motive (`GluingEnv.v`,
  `GluingSemantic.v`, `GluingIf.v`, `GluingGlue.v`,
  `GluingFundamental.v`'s `glue_fundamental`);
- soundness: a typed term in a context under no cofibration hypotheses
  is related by `nf_of` to its normal form at every fuel that suffices,
  and a well-formed type by `nfty_of` (`Soundness.v`'s `nbe_sound`,
  `nbe_sound_ty`); with completeness, equal terms, and equal types,
  share a normal form both are related to (`nbe_common`,
  `nbe_common_ty`).

It does not prove that two terms related to one normal form are equal,
so equality is not yet decided.

## Measures

Lines, `wc -l`, 3,222 added to C2-Plain's 8,855:

- Stab and presupposition, (q1) and (q2), 779: `Substitution.v`,
  `Functionality.v`, `Inversion.v`, `Presupposition.v`.
- Normal forms, (q3), 345: `NfOf.v`, `NfOfRen.v`.
- The gluing relation, (q4), 1,130: `Injectivity.v`, `Gluing.v`,
  `GluingConv.v`, `GluingRenaming.v`, `GluingTypes.v`,
  `GluingReflection.v`, `GluingReifyTy.v`.
- The fundamental lemma, (q5), 845: `GluingEnv.v`, `GluingSemantic.v`,
  `GluingIf.v`, `GluingGlue.v`, `GluingFundamental.v`.
- Soundness, (q6), 123: `Soundness.v`.

C2's files of these subjects (`Gluing*.v`, `NfOf*.v`,
`Normalization.v`) count 5,723 lines, for Π, Σ, paths and Kan
composition besides, and for plain terms only.

Effort: six batches, within the budget, all on 2026-11-01. No proof
was left stuck, and the plan needed no re-split.

## What broke or surprised

- Functionality of substitution needed `T_unglue` to take the Glue
  type's formation, as C2's takes its equivalence's typing
  (decisions.md, 2026-11-01), so that the open terms of two
  equivalences are judged in well-formed contexts.
- A system of open terms lives in a context extended by `T`, a type
  only where the cofibration holds, so its closure under renaming
  renames into a context asked to be well formed only at its faces'
  unifiers (`NfOfRen.v`).
- Without Π the gluing relation needs no shapes: it recurses on the
  syntactic type, since a Glue type's parts are its subterms.
- A glued Glue type asks, where its cofibration holds, that each open
  term of its equivalence send glued arguments to glued values after
  every renaming (`open_glued`). The fundamental lemma supplies it from
  the open term's own glued judgment at the glued substitution renamed
  and extended by the argument, so its motives are the glued judgments
  themselves, without C2's glued substitutions over cofibrations
  (`GluingSubst.v`) or its validity (`GluingValid.v`), which serve Π,
  Σ and Kan composition.
- The rule of `if` holds at every motive, Glue types included: the
  reification of types reads a motive's Glue parts, so the lemma asks
  no plainness. A normal form at `bool` is inverted by induction on
  `nf_of`, a `glue` ruled out by the injectivity of `Injectivity.v`,
  without C2's `NfOfInv.v`.

## Verdict

(a′) is sound on C2-Plain's fragment: with the completeness of
[lifting-plainness.md](lifting-plainness.md), its readback is a
normalization function whose normal forms keep a motive's Glue parts,
and its soundness needs no plainness. So the decision selects
going on by (a′): the next step of lifting plainness in C2 is the
clause of `com` at Glue types, its other untested half. Confidence is
moderate. The result does not show:

- Kan composition, whose case at Glue types reads the whole
  equivalence;
- Π, Σ and paths, where C2's `equiv T B` is not a pair of open terms
  of the Glue type, so `open_glued` would be written out of C2's
  clause at a Π type;
- that terms related to one normal form are equal (C2's
  `NfOfUnique.v`), so the decision of equality over (a′)'s normal
  forms is untested;
- universes and codes (C4), the circle (C3) and the checker.

A failure of the clause of `com` at Glue types, or of uniqueness over
normal forms with systems of types, would send the question back to
option (d).
