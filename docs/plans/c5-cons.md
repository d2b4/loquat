# Plan: C5's consistency, no closed term of the empty type

Part (b) of C5's Cons (owner decision of 2026-11-18, item 1, in
`docs/process/decisions.md`): the record `Consistent` of
`LibCert/Consistency.v` at C5, no term of the empty type in the empty
context with no cofibration assumed. Part (a), non-degeneracy, is
`theories/CartesianTarget/Consistency.v`. The route is decided in
`decisions.md`'s entry of 2026-11-19 on it, as revised by the entry
of the same day on the readback test: normal forms in the empty
context, with names allowed, whose shape readback writes. Delete this
file in the batch that lands its last part; `git log --
docs/plans/c5-cons.md` lists the batches that took parts from it.

Why readback's test and not names removed: a stuck composition at a
line of decodings of a neutral code (`Evaluation.v`'s `vcom_el`)
reads its base without a test, and its code names the direction, so
removing the free names of the closed term does not reach it. Instead,
every stuck composition that readback writes failed readback's own
test (its base not canonical, or an entry at a consistent clause of
another head), and the typing of a closed composition refutes the
failure (`ConsistencyClosed.v`'s `closed_ne_none`).

- (w2) The evaluator's invariant: every term that C5's evaluator
  writes, as a reading's payload or by readback, has the shape `wr` of
  `ConsistencyWritten.v`, a neutral reading's payload a neutral head.
  One statement per function of `Evaluation.v`'s mutual block but
  `readback_ty`, whose types `wr` does not read, as
  `ConsistencyEvalStmt.v`'s `nb_at`, with no premise on syntax, since
  `wr` constrains written terms only; the stuck tests by `rsys`'s
  entries (`sys_ents`) and, at sums and identity types, readback's
  head of a reading that is or is not an injection or a pair. About
  three batches: (w2a) the readings' predicate, the statement at a
  fuel, the small cases and `DomainCom.v`'s stuck compositions; (w2b)
  the eliminators and the compositions at sums, identity types and
  decodings; (w2c) readback, `readback_code` and every fuel, giving
  `wr` of `norm`'s output.
- (w3) `Consistent` at C5: a closed term of the empty type has a
  normal form by `Soundness.v`'s `nf_of_norm`, which (w2) makes `wr`,
  which `ConsistencyClosed.v`'s `closed_empty_none` refutes; its
  certificate in `Certificates/ConsCubical.v`, its audit line, and the
  Cons cell `present`. The files of the earlier route's parts (c1) to
  (c3), `ConsistencyNames.v`, `ConsistencyCof.v`, `ConsistencyBound.v`,
  `ConsistencyClauses.v`, `ConsistencyReadings.v`,
  `ConsistencyStuck.v`, `ConsistencyEval*.v` and `ConsistencyNorm.v`,
  which this route does not use, are deleted then, with their ledger
  rows.

Checkpoint: if (w2) takes more than four batches, price the
computability model of closed terms again (`decisions.md`).
