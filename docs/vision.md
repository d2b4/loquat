# Vision

Loquat specifies type systems in Rocq and proves their metatheory there.
It aims for range rather than depth in any one system: simple and
polymorphic λ-calculi, substructural and graded systems, systems that
bound cost or numerical error, session types for communication, and a
ladder of dependent type theories. Every system is written and proved
with one method, so the collection shows how a property's proof changes
from one system to the next.

The ladder of dependent type theories ends at a target: a type theory
for univalent foundations, specified and proved in the same framework.
The earlier systems are where the method is tried on smaller cases
first.

## The method

Every system is built in four layers, in this order.

1. **Specification.** Syntax with de Bruijn indices, and the typing and
   equality judgments written declaratively, as inductive relations. The
   specification is the reference the rest is proved against.
2. **Syntactic metatheory.** Stability of typing under renaming and
   substitution, then the properties provable by induction on
   derivations: preservation, progress, inversion, presupposition.
3. **Semantic metatheory.** A logical relation, or a model, whose
   fundamental lemma gives the properties induction cannot reach:
   normalization, canonicity, consistency, and for dependent theories
   injectivity of type constructors and subject reduction. For a
   system that bounds a resource, the soundness of the bound is proved
   here too.
4. **Algorithms.** A checker or an evaluator, proved sound and complete
   against layer 1, which gives decidability.

For dependent type theories the equality judgment is typed and includes
η. Conversion defined as untyped reduction needs confluence to prove
subject reduction and has resisted η-conversion in the largest existing
development of it. Typed equality gets injectivity and subject reduction
from the logical relation instead. This follows Abel, Öhman and
Vezzosi's method, which LogRel-Coq and `graded-type-theory` also use;
McTT uses normalization by evaluation in the same position.
[`literature.md`](literature.md) has the citations.

## Commitments

- **Closed theorems.** Every headline theorem is listed in
  `audit/Assumptions.v`, and `make verify` fails if any depends on an
  axiom. A theorem that needs an assumption takes it as a hypothesis,
  so the assumption shows in its statement.
- **Independent systems.** Each system owns its syntax and lemmas. Two
  systems share code only when the later one is declared an extension
  of the earlier, so a change to one system cannot break another by
  accident.
- **Recorded provenance.** Every file names what it follows or adapts,
  and the ledger records the upstream commit of any adapted code.
- **Options as parameters.** A system with design variants, such as the
  target's undecided features, takes them as parameters, and each
  theorem states which variants it needs.

## The target

The target is an intensional Martin-Löf type theory with η for Π and Σ,
identity types with a judgmental computation rule for J, a cumulative
hierarchy of Tarski universes with lifts that compute, and univalence
and propositional resizing taken as context variables rather than
rules. Universe polymorphism, resizing rules and a cubical stage come
later, if at all. The choice of theory is not final; the dependent
ladder in [`system-map.md`](system-map.md) is arranged so that each
step is useful whichever variant is chosen.

Two existing developments are close to the first rungs: LogRel-Coq, an
MLTT with one universe, Π, Σ, identity types and natural numbers, and
McTT, a verified checker for MLTT with a cumulative hierarchy. Both are
MIT-licensed Rocq. Adapting one of them is expected to be cheaper than
writing those rungs from scratch. Each such adaptation passes the
license gate and is recorded in the ledger.

## Out of scope

Loquat proves things about type systems; it is not a library of
mathematics proved inside one. Programs written in a system appear only
as examples and tests of its definitions.
