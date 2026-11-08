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

- (e3) The checker: a bidirectional checker for C4's terms, after C3's
  `Checker*.v` (its fragment of terms whose λ, pairs, `abort`, systems
  and `glue` stand in checking positions) with the cases of codes,
  decodings, universes and lifts after C4-SNe's `Checker.v`, proved
  sound and complete. Split into:
  - (e3e2) The deciders of typing, after C3's `CheckerDecision.v`:
    from `Checker.v`'s recursion, at a syntactic context whose
    well-formedness is decided type by type and which is read as
    closures (`CheckerCtx.v`'s `ctx_clo`), whether a type is well
    formed and whether a term has it, for terms of the fragment.
- (e4) The certificate under `theories/Certificates/`, after
  `DecCircle.v`, and the cell.
