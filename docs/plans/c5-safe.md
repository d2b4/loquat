# Plan: C5's Safe

The parts of C5's Safe (`CartesianTarget/`): reduction with subject
reduction and determinism (the map's Safe column), by C4's route, C4's
files over C1a-Conj's cofibrations with the rules of C5's new types.
Delete this file in the batch that lands its last part. Each part
leaves `make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (s2) `Inversion.v`, `EquivTyping.v`, `KanSystems.v`, `KanTyping.v`,
  `CtxConv.v`, `TypingInversion.v` and `FillTyping.v`: the inversions
  and the typing of composition's parts that the rest use.
- (s3) The typing of the Kan equations' right sides for paths, Π and Σ,
  Glue types, the circle and universes (`ComPathTyping.v`,
  `ComPiSigmaTyping.v`, `Functionality.v`, `WeakGlueTyping.v`,
  `FiberTyping.v`, `GlueTyping.v`, `ComGlueTyping.v`,
  `IdentitySquare.v`, `IdentityTyping.v`, `IdentityEquivTyping.v`,
  `IsEquivTyping.v`, `CircleTyping.v`, `ComUTyping.v`,
  `CodeInversion.v`), and of the new right sides: `natrec` at a
  successor, `sumrec` on an injection, J on a pair and the composition
  in an identity type.
- (s4) `Presupposition.v`: every judgment presupposes its context and
  types, with the rules of C5.
- (s5) `Reduction.v` and `SubjectReduction.v`, with `audit/cells.txt`'s
  C5 Safe line.
