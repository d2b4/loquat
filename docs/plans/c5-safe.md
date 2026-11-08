# Plan: C5's Safe

The parts of C5's Safe (`CartesianTarget/`): reduction with subject
reduction and determinism (the map's Safe column), by C4's route, C4's
files over C1a-Conj's cofibrations with the rules of C5's new types.
Delete this file in the batch that lands its last part. Each part
leaves `make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (s3c) The typing of the right sides of `sumrec` on an injection and of
  J on a pair. Inverting `tinl t : TSum A B` through `T_conv` gives only
  `t : A'` with `TSum A' B'` equal to `TSum A B`, and `TSum` has no
  injectivity at this stage, as `idpair` and `TId` have none; so
  `E_sumrec_inl`, `E_sumrec_inr` and `E_idJ_pair` should state the
  premises of their eliminator and constructor, as `E_fst_beta` does,
  and the stability proofs follow (a decision for that part's batch).
- (s4) `Presupposition.v`: every judgment presupposes its context and
  types, with the rules of C5.
- (s5) `Reduction.v` and `SubjectReduction.v`, with `audit/cells.txt`'s
  C5 Safe line.
