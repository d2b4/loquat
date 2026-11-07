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
  - (e3d) The checker on closures of the completeness model
    (decisions.md, 2026-11-07, part (e3c)), as C3's: deciders by
    recursion on the syntax, each case sound and complete at once, its
    searches over fuels justified by the closures' relations
    (decisions.md, 2026-11-07, part (e3d)). The fragment of C3's
    checker with C4-SNe's cases of codes, decodings, universes and
    lifts, its terms that read a type's head under absurd or pointed
    hypotheses. Split into:
    - (e3d3c) Paths, compositions, systems and the circle, which
      compare terms by CheckerTmConv.v's `tm_eq_closed`. Split into:
      - (e3d3c4) Paths. Split into:
        - (e3d3c4b) Path abstractions checked under no hypotheses or
          absurd ones: the closure's head read as a path closure
          (CheckerPath.v's `read_path`), the body checked against its
          line at the closures moved past a fresh dimension, and its
          ends compared with the closure's ends by reading both back.
        - (e3d3c4c) Path abstractions and applications under pointed
          hypotheses, the head read at the unifier of the face they
          entail.
      - (e3d3c5) Compositions.
    - (e3d3d) Glue types, `glue` and `unglue`, codes, decodings,
      universes and lifts.
  - (e3e) The recursion on the syntax over the fragment, and the
    deciders of typing, after C3's `Checker.v` and
    `CheckerDecision.v`.
- (e4) The certificate under `theories/Certificates/`, after
  `DecCircle.v`, and the cell.
