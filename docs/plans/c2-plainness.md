# Plan: lifting plainness in C2 by (a′)

C2's Dec decides equality only for plain terms, whose `if` motives
have no Glue type (decisions.md, 2026-10-23, option (c)). The
experiments on C2-Plain found variant (a′) of option (a) complete,
sound and with unique normal forms on C2-Plain's fragment
(`docs/experiments/lifting-plainness.md`, `plainness-soundness.md`,
`plainness-uniqueness.md`); their verdict sends lifting plainness in C2
on by (a′), starting with the clause of `com` at Glue types, the half
they leave untested. This plan was written on 2026-11-01, with the
route of its first part decided that day (decisions.md, 2026-11-01).
Delete this file in the batch that lands its last part.

C2's readback of a Glue type writes placeholders for its `T` and its
equivalence (`Evaluation.v`'s `readback_ty`), so two `if` motives
differing only there read back alike. (a′) reads them at the faces of
the cofibration: `T` as a chain of Glue types over `bool`, one for each
face, as C2-Plain's `rbsys_ty`, and the equivalence `f : equiv T B` as
a system of normal forms at `equiv T B`. Equal type closures must then
read back alike, so the model's equality of Glue closures (`cteq`,
`NbePer.v`, through `NbePerGlue.v`'s `gteq`) must relate the whole
equivalences where the cofibration holds, not only their functions.
`equiv T B` is not a subterm of the Glue type, so `cteq` cannot ask
`cper` there by its recursion on the type; it asks instead that the
equivalences read back to one normal form at `equiv T B`.

Parts left, each leaving `make verify` green; a part may be re-split
when it is built. Part (l1), on which they build, makes `cteq` ask the
agreement (`NbePer.v`'s `ceqv`), part (l2) reads Glue types so
(`Evaluation.v`'s `readback_ty`), equal type closures reading back
alike, and part (l3) relates types to (a′)'s normal types (`NfOf.v`'s
`nt_glue`, its `T` a chain at the faces, `nftysys_of`), closed under
renaming and conversion of the context, inverted, and unique
(`NfOfUnique.v`, by `SysFaces.v`'s `ty_eq_faces`), the half of (l5) on
types taken with it (decisions.md, 2026-11-01). Part (l4a) makes the
clause of glued Glue types (`GluingTypes.v`) relate the equivalence to
its readback at `equiv T B`, which the rule of Glue types gets where
`equiv T B` is glued valid (`GluingEquiv.v`), split from (l4)
(decisions.md, 2026-11-01), and part (l4b) reifies Glue types
(`GluingReifyTy.v`), so that every term is related to its normal form
and every type to its normal type (`Decision.v`'s `norm_sound`,
`normty_sound`), with no plainness. Part (l5), the uniqueness of terms
whose `if` motives have Glue types, needed no work of its own: (l3)
made the uniqueness of normal types cover Glue types, which is all the
case of `if` in `NfOfUnique.v` asks, so with (l4b) `tm_eq_norm`
holds for every term. Part (l6a) decides the equality of terms and of
types with no plainness, types still by inversion (`FaceDecision.v`,
`TypeDecision.v`, `Decision.v`), and the certificate's conversion on
all inputs (decisions.md, 2026-11-01).

- (l6b) the checker's domains without plainness (`Checker*.v`), the
  certificate's fragments (`Certificates/DecGlue.v`), `Plain.v` and
  `PlainDec.v` removed if nothing uses them, and C2's Dec cell.

After (l6), C3's Dec parts built on plainness and C4's (n4) are
re-planned once (decisions.md, 2026-10-31).
