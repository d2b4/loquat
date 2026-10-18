# Vision

Loquat specifies type systems in Rocq and proves their metatheory there.
It aims for range rather than depth in any one system: simple and
polymorphic λ-calculi, substructural and graded systems, systems that
bound cost or numerical error, session types for communication, and a
ladder of dependent type theories. Systems are free to use different
techniques, and the same system may appear more than once, proved two
ways, when the comparison is the point.

The ladder of dependent type theories ends at a target: a type theory
for univalent foundations, specified and proved in the same framework.
The earlier systems are where techniques are tried on smaller cases
first, so the target can use what worked.

## Discovery over uniformity

The goal is to find out which ways of specifying a type system and
proving its metatheory work well, and then to use them for the target.
A rule that every system use the same binder representation, proof
technique or file layout would settle those questions before the
evidence is in. So Loquat enforces only what protects trust and
provenance (the commitments below) and leaves technique to each system.

Where two techniques compete, both may be present. A variant of a system
lives in its own directory, proves the same properties, and records what
it cost and what it made easier in an experiment note under
`docs/experiments/`. A technique earns a recommendation from those notes,
not from this document.

## A shared vocabulary

Proofs are compared by property, and the
[system map](system-map.md) names the properties: the specification,
stability under substitution, safety, normalization, consistency, the
soundness of a resource or error bound, and decidable checking. Most
developments reach them in four stages: a declarative specification;
syntactic metatheory by induction on derivations; semantic metatheory,
usually through a logical relation or a model; and algorithms proved
against the specification. The stages are a way to describe where a
proof sits, not a required order or method.

Some techniques start as working hypotheses because the literature
favours them, and each can be overturned by an experiment:

- **Binders.** De Bruijn indices with parallel substitution, as STLC
  uses, match the developments a dependent rung would adapt. Locally
  nameless terms, scope-indexed terms and intrinsically typed terms are
  alternatives worth comparing; `docs/standards/binders.md` lists them.
- **Conversion in dependent theories.** A typed equality judgment with
  η, with injectivity and subject reduction obtained from a logical
  relation, as in Abel, Öhman and Vezzosi's method, which LogRel-Coq and
  `graded-type-theory` use; McTT uses normalization by evaluation in the
  same position. Untyped conversion with confluence, as in MetaRocq, has
  resisted η there. [`literature.md`](literature.md) has the citations.
- **Design options as parameters.** A system with variants, such as the
  target's undecided features, can take them as parameters, so each
  theorem states which variants it needs.

## Commitments

These are the rules every system follows, because each protects a
property no experiment should trade away.

- **Closed theorems.** Every headline theorem is listed in
  `audit/Assumptions.v`, and `make verify` fails if any depends on an
  axiom. A theorem that needs an assumption takes it as a hypothesis,
  so the assumption shows in its statement.
- **Independent systems.** Each system owns its syntax and lemmas. Two
  systems share code only when the later one is declared an extension
  of the earlier, so an experiment in one system cannot break another.
  Independence is also what makes variants cheap.
- **Recorded provenance.** Every file names what it follows or adapts,
  and the ledger records the upstream commit of any adapted code.
- **A passing build.** `make verify` passes on `main`.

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
