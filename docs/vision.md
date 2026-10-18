# Vision

Loquat specifies type systems in Rocq and proves their metatheory there.
It aims for range rather than depth in any one system: simple and
polymorphic λ-calculi, substructural and graded systems, systems that
bound cost or numerical error, session types for communication, and a
ladder of dependent type theories. Systems are free to use different
techniques, and the same system may appear more than once, proved two
ways, when comparing the two is useful.

Nearly every result in the map is already known on paper, and most
have been mechanized before: STLC in *Software Foundations*, the first
dependent rungs in LogRel-Coq and McTT. Loquat restates them in one
repository so that techniques can be compared on the same systems; each
file's header and [`sources/ledger.md`](sources/ledger.md) credit the
work it follows.

The ladder of dependent type theories ends at a target: a type theory
for univalent foundations, specified and proved in the same framework.
The earlier systems are where techniques are tried on smaller cases
first, so the target can use what worked.

## Discovery over uniformity

The goal is to find out which ways of specifying a type system and
proving its metatheory suit the systems in the map, and then to use them
for the target. Others have compared these techniques before, notably
the POPLmark challenge ([`literature.md`](literature.md)); Loquat asks
the narrower question for its own systems. A rule that every system
use the same binder representation, proof technique or file layout
would settle those questions before the evidence is in. So Loquat enforces only what protects trust and
provenance (the commitments below) and leaves technique to each system.

Where two techniques compete, both may be present. A variant of a system
lives in its own directory, proves the same properties, and records what
it cost and what it made easier in an experiment note under
`docs/experiments/`. The standards recommend a technique only on the
evidence of those notes.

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

Three choices start as working hypotheses, each taken from the
developments named with it, and an experiment can overturn any of them:

- **Binders.** De Bruijn indices with parallel substitution, as STLC
  uses, match the developments a dependent rung would adapt. Locally
  nameless terms, scope-indexed terms and intrinsically typed terms are
  alternatives worth comparing; `docs/standards/binders.md` lists them.
- **Conversion in dependent theories.** A typed equality judgment with
  η, with injectivity and subject reduction obtained from a logical
  relation, as in Abel, Öhman and Vezzosi's method, which LogRel-Coq and
  `graded-type-theory` use; McTT uses normalization by evaluation in the
  same position. MetaRocq follows Rocq's kernel more closely, with
  untyped conversion and subject reduction proved through confluence;
  its conversion does not yet include η. [`literature.md`](literature.md)
  has the citations.
- **Design options as parameters.** A system with variants, such as the
  target's undecided features, can take them as parameters, so each
  theorem states which variants it needs, as MetaRocq's checker flags
  do.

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

The first rungs have already been mechanized by others: LogRel-Coq
(Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet), an MLTT with one
universe, Π, Σ, identity types and natural numbers, and McTT (Jang,
Gaulin, Hu and Pientka), a verified checker for MLTT with a cumulative
hierarchy. Both are MIT-licensed Rocq. Loquat expects to adapt one of
them rather than rewrite those rungs; each adaptation passes the license
gate, keeps the upstream notice, and is recorded in the ledger.

## Out of scope

Loquat proves things about type systems; it is not a library of
mathematics proved inside one. Programs written in a system appear only
as examples and tests of its definitions.
