# Plan: C4's Dec

The parts of C4's Dec (`CartesianUniverses/`): decidable type checking,
by a checker proved sound and complete, with a certificate (the map's
Dec column). Delete this file in the batch that lands its last part.
Each part leaves `make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianUniverses`.

## Route

C4's Norm gives the decision of equality: a typed term is related by
`nf_of` to its normalization (`Soundness.v`), and terms equal at a type
normalize alike (`NbeCompleteness.v`), likewise for types, so equality
under no hypotheses is decided by comparing normalizations, as
C2-Plain's `Decision.v` does, types included, with no inversion of type
equality. Under hypotheses it is decided face by face, as C2-Plain's
and C3's `FaceDecision.v`.

## Parts

- (e4) The certificate under `theories/Certificates/`, after
  `DecCircle.v`, and the cell.
