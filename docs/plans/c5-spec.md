# Plan: C5's Spec

The parts of C5's Spec (`CartesianTarget/`): its syntax, judgments and
examples (the map's Spec column). Delete this file in the batch that
lands its last part. Each part leaves `make verify` green and may split
further. Landed parts are in `git log -- theories/CartesianTarget`.

## Route

C4's files restated over C1a-Conj's cofibrations, which have the
conjunction and the equality of interprovable cofibrations that the
identity type's Kan operation needs (decisions.md, 2026-11-07), with
D5's other type formers and the identity type of Angiuli et al. (MSCS
2021, §2.16, pp. 453–455):

- natural numbers (§2.14, p. 451), the empty type, unit with η, and
  binary sums, with their codes in every universe. Their composition
  is a formal constructor that computes only where the tube and the
  base are one constructor, as C4's at `bool` (the map's C5 notes),
  following Cohen, Coquand, Huber and Mörtberg (arXiv 1611.02108v1,
  §4.5, p. 11) for natural numbers;
- the identity type `Id A a0 a1`, its elements `(α, p)` a path with the
  cofibration where it is constant, equal when their cofibrations are
  interprovable and their paths equal, its Kan operation (p. 455), and
  J, a term former carrying the type `A`, whose equation on a pair is
  the paper's definition by transport and the contractibility of
  singletons (p. 454), so that its equation on `refl` is derived.

## Parts

- (s2) The laws of substitution and of contexts (C4's `SyntaxLaws.v`,
  `SubstLaws.v`, `ContextLaws.v`), and the right sides of the Kan
  equations, with transport, singleton contractibility and J's
  (`KanEquations.v`, `ComLaws.v`).
- (s3) Equivalences, the composition of Glue types and of the
  universe (C4's `Equivalences.v`, `ComGlue.v`, `ComGlueLaws.v`,
  `IdentityEquiv.v`, `ComU.v`).
- (s4) The judgments (`Typing.v`, `Induction.v`) and an `Example` for
  each judgment and new rule (`Examples.v`); the Spec cell.
