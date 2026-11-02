# Plan: lifting plainness in C3 by (a′)

C3's Dec decides equality only for plain terms, whose `if` and `s1ind`
motives have no Glue type (decisions.md, 2026-10-31). C2 lifted
plainness by variant (a′) in parts (l1) to (l6b), landed 2026-11-01
(`git show 022992b^:docs/plans/c2-plainness.md` keeps that plan), and
the decision of 2026-10-31 on C3's Dec re-plans C3's parts built on
plainness once (decisions.md, 2026-11-01). C3's files are C2's with the
circle added, so each part below ports C2's commit of the same part
onto C3's files, adding the circle's cases where C3's statements have
them. This plan was written on 2026-11-01. Delete this file in the
batch that lands its last part.

Part (l1), on which the others build, makes `cteq` ask that the
equivalences of two Glue closures read back alike where the
cofibration holds (`NbePer.v`'s `ceqv`), as C2's `ceaa20f`. Part
(l2) reads a Glue type's `T` and equivalence at the faces of its
cofibration (`Evaluation.v`'s `readback_ty`), equal type closures
reading back alike, as C2's `5e6970f`, with the case of C3's own
`EvalSubstOrder.v`; C2's later move of type readback out of
`NbeReify.v` (`9ccd5ec`) was ported after part (l3), as the fix of the review
`10971d3`.
Part (l3) relates types to normal Glue types that keep `T` as a
chain at the faces and their equivalence as a system (`NfOf.v`'s
`nt_glue`, `nftysys_of`), closed under renaming and conversion of the
context, inverted, and unique (`NfOfUnique.v`, `SysFaces.v`'s
`ty_eq_faces`), as C2's `5795e93`.

Part (l4a) relates a glued Glue type's equivalence to its readback
at `equiv T B`, which the rule of Glue types gets where `equiv T B` is
glued valid (`GluingEquiv.v`), as C2's `c09ed9e`, with the glued
fundamental lemma's motive at terms `gw_tm` (`61f8c4a`), and the
case of C3's own `GluingSubstOrder.v`.

Part (l4b) relates glued Glue types to their normal types
(`GluingReifyTy.v`), so that the rule of `if` (`GluingIf.v`), and that
of `s1ind` at a scrutinee read as a normal form (`GluingS1indNf.v`,
`GluingS1indEnv.v`), hold at every motive, with the soundness of type
readback at plain types (`Decision.v`'s `normty_sound`), as C2's
`773cd41` without dropping plainness. It was re-split when built
(decisions.md, 2026-11-01): `s1ind` at a stuck composition is glued to
a composition at its motive's line, and the gluing's Kan property at
one environment (`GluingComAtAll.v`'s `glued_com_at_all`) holds only
at lines free of Glue types, a case C2's `if` does not need.

Parts left, in order, each leaving `make verify` green; a part may be
re-split when it is built.

- (l4c) the Kan property of the gluing at one environment at Glue
  lines (`GluingComAtLine.v`'s `glued_com_at` at `TGlue`), so that
  `glued_com_at_all` holds at every line: C3's rule of `com` at a Glue
  line in the glued judgments (`GluingComGlue.v`,
  `GluingComGlueRule.v`, `GluingComGlueValid.v`) restated at one
  environment, as `GluingComAtPi.v` restates the rule at Π lines.
  Split when started:
  - (l4c1), landed: the clause of glued Glue types
    (`GluingTypes.v`'s `rglued_ty`) asks the whole equivalence glued
    at `equiv T B` where the cofibration holds, not only its function,
    since `com_glue` contracts fibers by its second component
    (`GluingTypeParts.v`'s `glued_ty_equiv_all`).
  - (l4c2a), landed: the composition `b'` of the `unglue`s of the
    tube and the base in `B` glued at one environment
    (`GluingComAtUnglue.v`'s `glued_com_unglue_at`), from
    `GluingReflectionLaws.v`'s `rglued_unglue_at`, the `unglue` of a
    term glued at the stages of a property closed under further
    stages, such as a tube's.
  - (l4c2b) the rest of `icom_glue` at one environment, at the value
    level (`GluingComGlue.v`'s `glued_icom_glue`, through
    `GluingFiber.v`), split when started:
    - (l4c2b1), landed: `glue_to_fiber` of an element glued at a
      glued Glue line, where the cofibration holds, and an
      equivalence's contraction of the fiber over a glued point
      (`GluingFiberAt.v`'s `rglued_glue_to_fiber_eval`,
      `glued_equiv_contr_eval`).
    - (l4c2b2), landed: `contr_extend` at one environment, where
      `glued_com_at` holds at the constant line of a glued type
      (`GluingContrAt.v`'s `glued_contr_extend_eval`), and
      `glued_com_at` at lines of fibers from `glued_com_at` at every
      substitution of dimensions in `T` and `B`
      (`glued_com_at_hfiber`). `glued_com_at` asks its line glued as a
      type, which the fiber's line is not yet.
    - (l4c2b3), landed: glued types closed under renaming of the
      context (`GluingTypesRen.v`'s `rglued_ty_ren`, `glued_ty_ren`),
      since the clause of Σ types asks the family at every renaming,
      and so the fiber of a function glued at a Π type over a glued
      point glued as a type at one environment (`GluingContrAt.v`'s
      `glued_ty_hfiber`).
    - (l4c2b4a), landed: the weak glue at one environment
      (`GluingWglueAt.v`'s `glued_wglue_eval`), from `glued_com_at` at
      `B`'s constant line, its adjusting composition
      (`glued_wglue_hcom`) asking the fiber's path, second component
      and `unglue` glued at the stages where their cofibrations hold
      (`GluingPartialAt.v`'s `rglued_path_tube_at`, `rglued_snd_at`,
      `rglued_unglue_eval_at`). Its cofibrations are `csubst delta` of
      the codes', as `glued_com_at` asks; (l4c3) meets the Glue line's
      cofibrations by judgmental equality.
    - (l4c2b4b), landed: `icom_glue` at one environment, from
      `glued_com_at` at `B`'s constant line and (l4c2b4a), split when
      started:
      - (l4c2b4b1), landed: the tube at the target glued at the
        stages where `c ∨ r = r'` holds, at any line
        (`GluingIcomTubeAt.v`'s `rglued_icom_tube_at`), and, where the
        Glue line's cofibration holds at `r'`, the extension of the
        fiber over `b'` glued to its value
        (`GluingIcomFiberAt.v`'s `rglued_icom_fiber_at`), from
        `glued_com_at` at every substitution of dimensions in `T` and
        `B`, which `glued_com_at_hfiber` needs.
      - (l4c2b4b2), landed: `icom_glue` glued to its value by
        `glued_wglue_eval` (`GluingIcomAt.v`'s
        `glued_icom_glue_eval`), at a Glue line whose cofibration is
        `csubst (dup delta)` of the code's, as `glued_wglue_eval` asks.
  - (l4c3) `com_glue` and `com` at a Glue line at one environment
    (`GluingComGlueRule.v`'s reading: `com` at `T` where `∀z.α` holds,
    `com_glue` elsewhere), and `glued_com_at_all` at every line. Split
    when started:
    - (l4c3a), landed: a glued Glue line glued, and equal, to the Glue
      type on its code's cofibration under the stage
      (`GluingGluePartAt.v`'s `glued_ty_glue_cof`), the form
      `glued_icom_glue_eval` asks; the composition restaged at a stage
      where `∀z.α` holds, a composition at `T` (`glued_glue_part_at`);
      and there the composition at the Glue line glued to the value of
      `com` at `T` (`rglued_com_glue_part_at`).
    - (l4c3b), landed: `com_glue` at one environment
      (`GluingComGlueAt.v`'s `glued_com_glue_eval_at`), by
      `glued_icom_glue_eval`, its tube glued where `c ∨ ∀z.α` holds
      (`rglued_com_glue_tube_at`), as `T`'s filler where `∀z.α` holds
      (`GluingComAtFill.v`'s `glued_fill_at` at the restaged
      composition).
    - (l4c3c), landed: `glued_com_at` at `TGlue` (`GluingComAtGlue.v`'s
      `glued_com_at_glue`), from (l4c3a) and (l4c3b) by Evaluation.v's
      reading, and `glued_com_at_all` at every line
      (`GluingComAtAll.v`), so that `GluingS1indHcomCase.v` no longer
      asks its motive free of Glue types.
- (l4d), landed: plainness dropped from `s1ind` at a composition
  (`GluingS1indHcom.v`'s `s1ind_ih_gs1`, whose premise `gfree C` no
  longer had a use, and `GluingS1ind.v`), the
  fundamental lemma (`GluingFundamental.v`) and `norm_sound`,
  `normty_sound` and `tm_eq_norm` (`Decision.v`), the rest of C2's
  `773cd41`.
- (l6a), landed: equality of terms and of types decided with no plainness,
  under cofibration hypotheses face by face, and the certificate's
  conversion on all inputs (`FaceDecision.v`, `TypeDecision.v`,
  `Certificates/DecCircle.v`), as C2's `79548ef`.
- (l6b) the checker's domains and the certificate's fragments without
  plainness (`Checker*.v`, `Whd.v`), `PlainDec.v` removed if nothing
  uses it, and C3's Dec cell, as C2's `022992b`.

C2's (l5) needed no work of its own, and C3's needs none either:
`NfOfUnique.v`'s case of `s1ind` asks, as that of `if`, only the
uniqueness of normal types, which (l3) extends to Glue types.
