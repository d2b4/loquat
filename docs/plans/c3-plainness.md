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

Parts left, in order, each leaving `make verify` green; a part may be
re-split when it is built.

- (l4b) glued Glue types reify to their normal types, and every term
  and type is related to its normal form with no plainness
  (`GluingReifyTy.v`, `Decision.v`'s `norm_sound`), as C2's `773cd41`;
  plainness is dropped from the rule of `if` and from the circle's
  `s1ind` (`GluingS1ind*.v`), which has no counterpart in C2.
- (l6a) equality of terms and of types decided with no plainness,
  under cofibration hypotheses face by face, and the certificate's
  conversion on all inputs (`FaceDecision.v`, `TypeDecision.v`,
  `Certificates/DecCircle.v`), as C2's `79548ef`.
- (l6b) the checker's domains and the certificate's fragments without
  plainness (`Checker*.v`, `Whd.v`), `PlainDec.v` removed if nothing
  uses it, and C3's Dec cell, as C2's `022992b`.

C2's (l5) needed no work of its own, and C3's needs none either:
`NfOfUnique.v`'s case of `s1ind` asks, as that of `if`, only the
uniqueness of normal types, which (l3) extends to Glue types.
