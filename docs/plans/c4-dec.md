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
  - (e3d) The checker and its soundness, on closures of the
    completeness model (decisions.md, 2026-11-07, part (e3c)). Split
    into:
    - (e3d1b) The parts of a closure's head related at every renaming:
      unfolding (`CheckerHead.v`'s `cwhd`) commuting with renaming the
      closure's environment, so that a closure related to a valid type
      that reads as a Π, Σ or path type (`HeadInversion.v`) unfolds to
      one whose parts are related (`crel_ty`) to the parts of a type of
      that former equal to it, a Π's domain extending the related
      contexts. It tests the route: if the relation does not carry
      through the extension, (e3c) is decided again.
    - (e3d2) Closures compared by reading them back at found fuels:
      two related to valid types read alike exactly when the types are
      equal; under hypotheses face by face, at the stages of the faces'
      unifiers.
    - (e3d3) The checker on closures: the fragment of C3's checker with
      C4-SNe's cases of codes, decodings, universes and lifts, its
      terms that read a type's head under absurd or pointed
      hypotheses.
    - (e3d4) Its soundness.
  - (e3e) Its completeness, from `Injectivity.v` and
    `InjectivityFaces.v`, and the deciders of typing, after C3's
    `CheckerDecision.v`.
- (e4) The certificate under `theories/Certificates/`, after
  `DecCircle.v`, and the cell.
