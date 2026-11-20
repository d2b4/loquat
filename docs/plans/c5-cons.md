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
  and `ConsistencyStuck.v`; (c3b), the invariant, by induction on the
  fuel over `eval`'s mutual block, as `EvalStageExt.v`'s `eval_vrel`,
  is `ConsistencyEvalStmt.v` (`nb_at`), the files of its steps, and
  `ConsistencyEval.v`, whose `nb_all` gives it at every fuel. Open:
  - (c3c) `norm` of a closed term with no free name, at a type with
    none, writes a term with none, by `nb_all` at `k = 0`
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

Checkpoint: (c3a) and (c3b) took six batches (from 78386c69 on,
`git log -- docs/plans/c5-cons.md`); the other option of the decision, a
computability model of closed terms with no free name, was priced
then, and the route kept (`decisions.md`, entry of 2026-11-19 on the
checkpoint). If (c3c) and (c4) together take more than three more
batches, price it again before going on.
