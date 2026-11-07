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
  - (e3c) Decide how the checker reads the head of a type it infers,
    under the reversible-decision rule, with an entry in
    `docs/process/decisions.md`. C3 reads it by `whd` and inversion of
    type equality; C4 has none. `HeadInversion.v` (part (e3c0)) reads
    an inferred type's head off its normal type, found by search, with
    the parts known to exist but not computed; what is left to decide
    is how the checker gets parts it can compute with, such as the
    domain that extends the context when it checks a λ against an
    inferred Π type. Obstacles found by part (e3a): normal
    types are not typed (a normal Glue type's chain and a neutral
    `unglue`'s placeholder, `NfOf.v`'s header), so C4-SNe's reading of
    the inferred type's normal type does not carry over; a decoding of
    a code that is not a code former (a redex, or a system of codes)
    equals a former without being one; and under hypotheses a decoding
    of a system of codes may have a different head on each face. Routes
    to weigh: inferred types as closures `(A, ρ, δ)` read by evaluation
    (Evaluation.v's `readback_ty` already reads the head of `TEl c`
    from `c`'s value, a closure of its decoding), specified by the
    completeness model at the identity environment (`cteq`, as
    `GluingPiParts.v`'s `nbety_of_cteq`); or a syntactic `whd` that
    unfolds decodings of code formers, with a fragment that keeps the
    codes in types canonical. To be split again once decided.
  - (e3d) The checker and its soundness.
  - (e3e) Its completeness, from `Injectivity.v` and
    `InjectivityFaces.v`, and the deciders of typing, after C3's
    `CheckerDecision.v`.
- (e4) The certificate under `theories/Certificates/`, after
  `DecCircle.v`, and the cell.
