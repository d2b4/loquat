# Lifting plainness from C2's Dec

The experiment of the map's "Experiments" section, owner request of
2026-10-23. Until its last part lands, this file holds its plan; that
part replaces the plan by the note that `README.md` describes.

## Question

C2 decides equality only for plain terms, whose `if` motives have no
Glue type (decisions.md, 2026-10-23, option (c)). Can plainness be
lifted, by option (a) of that decision (`cteq` relates a Glue type's
equivalences as full equivalences, and readback reads a motive's Glue
parts at the faces) or by option (d) (compare `if` motives by the
decision of type equality), the cheaper first?

- If a route works, lifting plainness in C2 is planned, C3's (d6d4)
  and (d7) and C4's (n4) are stated for all terms, and C3's parts built
  on plainness are re-planned once.
- If neither works within the budget, plainness is a documented
  boundary of the cubical branch, and C4's plan says what it means for
  codes of Glue types under `TEl`.

Budget: six batches, (p1) to (p6) below.

## The design question settled first

Option (a) as the decision states it has readback write a motive's
Glue type `Glue [a ↦ (T, f)] B` with its `T` and `f` read at the faces
of `a`. Where `a` has one face `i = r`, the instance at that face is
equal to `T` under `a`, by entailed equality of dimensions. Where it
has several, as `∂i` has, the instances at the faces would have to be
written as one type, which C2's syntax cannot do: its types have no
systems (`TE_split` is only an equation), and its domain's stages,
substitutions of dimensions, carry no cofibration hypotheses under
which `T` could be read whole. Sterling and Angiuli's normal Glue types
take their `T` as a partial normal type, defined on the cofibration
(arXiv 2101.11479v2, Fig. 7, p. 9), not as one normal type of the
syntax.

The decider does not need its normal forms to be terms. So the first
variant tried, (a′), reads back into normal forms of the experiment's
own, in which a Glue type's `T` and the parts of its equivalence are
systems over the faces of its cofibration, as `rbsys` already writes
the part of a `glue`; the decision compares these. Its soundness
relates a term to such a normal form, as C2's `NfOf.v` relates a term
to a representative. Option (d) is tried only if (a′) fails.

## The small system

C2-Plain (`theories/CartesianGlue_Plain/`): C2's syntax and its laws,
with judgments of its own for booleans, the dependent `if`, Glue
types, `glue`, `unglue`, `abort` and systems, under cofibration
hypotheses. An equivalence is `qeqv f g`, a pair of open terms: `f`
from `T` to `B`, which `unglue` applies where the cofibration holds,
and `g` from `B` to `T`, which only `TE_glue` reads, as C2's `cteq`
reads only the function of an equivalence. The counterexample of the
finding of 2026-10-23 is restated with motives that differ only in
`g` (`Examples.v`).

It leaves out, so the result does not show them:

- Kan composition, whose case at Glue types reads the whole
  equivalence: C2's `cteq` laws in (d3) and (d4) at `com` are not
  tested.
- Π, Σ and paths, so that the full equivalence's relation is the
  relation of two functions at `T` and `B`, both subterms of the Glue
  type, where C2's `equiv T B` is not a subterm and its relation would
  be written out of `T`'s and `B`'s.
- Universes and codes (C4), the circle (C3), and the checker.

## Parts

- (p1) Spec and Stab: the judgments, their stability under stronger
  cofibration contexts, dimension substitution and renaming, and the
  counterexample typed (`Typing.v`, `Stability.v`, `Examples.v`),
  landed.
- (p2) The domain, evaluation and readback by fuel: C2's readback,
  which loses a motive's Glue parts, and (a′)'s, into normal forms
  whose Glue types carry systems of their parts; computed on the
  counterexample, the first readbacks agree and the second differ
  (`Domain.v`, `Evaluation.v`, `NormExamples.v`), landed. A system of
  types is written as a chain of Glue types over `bool`, one for each
  face, since C2's syntax has no systems of types.
- (p3) The completeness model, its Glue clause relating both parts
  of the equivalences at the stages where the cofibration holds, and
  its laws.
- (p4) The fundamental lemma of the model and the completeness of
  (a′)'s readback.
- (p5) Soundness: a relation between terms and normal forms, glued to
  the values, and its fundamental lemma.
- (p6) The decision of equality for every term of the fragment, and
  this file's note.
