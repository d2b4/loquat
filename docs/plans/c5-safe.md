# Plan: C5's Safe

The parts of C5's Safe (`CartesianTarget/`): reduction with subject
reduction and determinism (the map's Safe column), by C4's route, C4's
files over C1a-Conj's cofibrations with the rules of C5's new types.
Delete this file in the batch that lands its last part. Each part
leaves `make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (s4) `Presupposition.v`: every judgment presupposes its context and
  types, with the rules of C5. `ScontrData.v`'s `sdata` takes that
  `Λ_.a0` is a path from `a0` to `a1` under `α`, the presupposition of
  `T_idpair`'s equation; the case of `E_idJ_pair` gets it from the
  induction hypothesis on that premise, for `TransportTyping.v`'s
  `has_ty_idJ_pair`.
- (s5) `Reduction.v` and `SubjectReduction.v`, with `audit/cells.txt`'s
  C5 Safe line.
