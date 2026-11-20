# Plan: C5's consistency, no closed term of the empty type

Part (b) of C5's Cons (owner decision of 2026-11-18, item 1, in
`docs/process/decisions.md`): the record `Consistent` of
`LibCert/Consistency.v` at C5, no term of the empty type in the empty
context with no cofibration assumed. Part (a), non-degeneracy, is
`theories/CartesianTarget/Consistency.v`. The route is decided in
`decisions.md`'s entry of 2026-11-19 on it: normal forms in the
context with no free dimension name. Delete this file in the batch
that lands its last part; `git log -- docs/plans/c5-cons.md` lists the
batches that took parts from it.

Why the route needs names removed: C5's dimension names are not scoped
by a context, so a closed term may name dimensions, and a composition
over a cofibration that names them is stuck there with no term
variable (`NormalForms.v`'s `ne_com`, and `NfOf.v`'s `no_com`, which
states no side condition). Such a closed neutral at the booleans is
eliminated by `tif` into any type, so "a neutral has a variable at its
head" fails in the empty context. With no free name, a cofibration is
true or false, and a composition over a false one whose base is a
constructor reads back as its base, so a neutral needs a variable.

- (c3) Normalization (`Evaluation.v`'s `norm`) of a closed term that
  names no dimension (`ConsistencyNames.v`'s `tm_dfree`) at a type
  that names none writes a normal form that names none: an invariant
  of `eval`, the compositions of `DomainCom.v` and `readback` over
  readings at stages, the stage applied to a term's names being the
  only source of free names besides the fresh ones bound under a
  binder. Split in three; (c3a), the predicates, is
  `ConsistencyBound.v`, `ConsistencyClauses.v`, `ConsistencyReadings.v`
  and `ConsistencyStuck.v`:
  - (c3b) The invariant, by induction on the fuel over `eval`'s
    mutual block, as `EvalStageExt.v`'s `eval_vrel`: a term below `k`
    through its stage, under an environment below `k`, has a value
    below `k`, and readback of a value below `k`, at a type below `k`
    through its stage, writes a term below `k`. Stated at a fuel in
    `ConsistencyEvalStmt.v` (`nb_at`), one step lemma per function from
    `nb_at n` to its statement at `n + 1`; the derived syntax
    (`ConsistencyEvalSyntax.v`) and the steps of reflection, the
    projections, `unglue` and application (`ConsistencyEvalSmall.v`)
    are done. Open, in order:
    - (c3b2) the steps of `vif`, `vnatrec`, `vemptyrec`, `vsumrec`,
      `vidJ` and `vs1ind`;
    - (c3b3) the steps of `vcom_el`, `vcom_sum` and `vcom_id`;
    - (c3b4) the steps of `readback`, `readback_ty` and
      `readback_code`;
    - (c3b5) the step of `eval` and the induction on the fuel.
  - (c3c) `norm` of a closed term with no free name, at a type with
    none, writes a term with none, by (c3b) at `k = 0`
    (`tm_nb_dfree`).
- (c4) What readback writes for a neutral at a type: a variable, a
  path applied at a name, or an elimination or stuck composition whose
  scrutinee or base is neutral, except a stuck composition whose
  cofibration has a clause that is not absurd (`DomainCom.v`'s
  `rstuck` and its siblings read a constant base under an all-absurd
  tube as the base). Stated over `norm`'s outputs, not over
  `NormalForms.v`'s `ne`, whose `nf_sys` admits entries at absurd
  clauses, so that its `ne_com` holds of closed terms with no free
  name.
- (c5) No closed normal form of the empty type that names no
  dimension, by (c4) and `ConsistencyCof.v`'s `dfree_canon_absurd`
  (every clause of a stuck composition's tube absurd when its
  cofibration names no dimension and does not hold), and `Consistent` at C5 from
  `Soundness.v`'s `nf_of_norm` at `ConsistencyNames.v`'s
  `empty_dfree`; its certificate in `Certificates/ConsCubical.v`, its
  audit line, and the Cons cell `present`.

Checkpoint: if (c3) and (c4) together take more than six batches,
stop and price the other option of the decision, a computability
model of closed terms with no free name, before going on.
