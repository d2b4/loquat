# Vision

Loquat specifies type systems in Rocq and proves their metatheory there,
so that ways of doing this can be compared on many systems before they
are used on one hard one. The systems range from simple and polymorphic
λ-calculi, through substructural and graded systems, systems that bound
cost or numerical error, and session types, to a ladder of dependent
type theories. The ladder ends at the target: a type theory for
univalent foundations, specified and proved under the same rules as the
rest.

Nearly every result in the map is already known on paper, and most have
been mechanized before: STLC in *Software Foundations*, the first
dependent rungs in LogRel-Coq and McTT. Loquat restates them in one
repository so that techniques can be compared on the same systems; each
file's header and [`sources/ledger.md`](sources/ledger.md) credit the
work it follows.

## Discovery over uniformity

Loquat's open question is which ways of specifying a type system and
proving its metatheory suit the systems in its map, and through them
the target. Others have compared these techniques before, notably in
the POPLmark challenge ([`literature.md`](literature.md)); Loquat asks
the narrower question for its own systems.

So each system chooses its own binder representation, proof techniques
and file organization. A shared rule for these would settle the
question before the evidence is in; the only shared rules are the four
[commitments](#commitments). Where two techniques compete, both may be
present. A variant of a system lives in its own directory, proves the
same properties, and records what it cost and what it made easier in an
experiment note under `docs/experiments/`. The standards recommend a
technique only on the evidence of those notes.

## A shared vocabulary

The [system map](system-map.md) compares proofs by property. Its
properties are the specification, stability under substitution, safety,
normalization, consistency, the soundness of a resource or error bound,
and decidable checking.

Developments such as MetaRocq and LogRel-Coq reach these properties in
roughly four stages: a declarative specification; syntactic metatheory,
by induction on derivations; semantic metatheory, usually through a
logical relation or a model; and algorithms proved against the
specification. Loquat uses the stages to say where a proof sits, not as
a required order or method.

Three choices start as working hypotheses, each taken from the
developments named with it. An experiment can overturn any of them.

- **Binders.** STLC and System T use de Bruijn indices with parallel
  substitution, as LogRel-Coq and MetaRocq do, so a dependent rung
  adapted from either can keep its representation.
  `docs/standards/binders.md` lists the alternatives worth comparing:
  locally nameless, scope-indexed and intrinsically typed terms.
- **Conversion in dependent theories.** The dependent rungs start from
  a typed equality judgment that includes η, which the target needs for
  Π and Σ. In Abel, Öhman and Vezzosi's method, used by LogRel-Coq and
  `graded-type-theory`, a logical relation over that judgment gives
  injectivity and subject reduction; McTT uses normalization by
  evaluation in the same place. MetaRocq stays closer to Rocq's kernel:
  its conversion is untyped, subject reduction comes from confluence,
  and η is not yet included. [`literature.md`](literature.md) has the
  citations.
- **Design options as parameters.** A system with variants, such as the
  target with its undecided features, can take them as parameters, so
  that each theorem states which variants it needs. MetaRocq's checker
  flags work this way.

## Commitments

Every system follows these four rules; experiments may vary anything
else.

- **Closed theorems.** Every headline theorem is listed in an audit
  file under `audit/`, and `make verify` fails if any depends on an
  axiom. A theorem that needs an assumption takes it as a hypothesis,
  so the assumption shows in its statement.
- **Systems own their statements.** Each system owns its syntax,
  judgments and headline theorems. Systems may share code, through a
  common library or by declared extension, but only files whose
  statements hold unchanged in every system that imports them, and each
  system's audit covers what it uses
  ([`standards/systems-and-layers.md`](standards/systems-and-layers.md)).
  A system may also stay fully independent, which keeps variants cheap.
  Until 2026-10-19 systems shared code only by extension; the owner
  then allowed sharing, without requiring it.
- **Recorded provenance.** Every file names the work it follows or
  adapts, and the ledger records the upstream commit of any adapted
  code.
- **A passing build.** `make verify` passes on `main`.

## The target

The target is an intensional Martin-Löf type theory with:

- η for Π and Σ;
- identity types with a judgmental computation rule for J;
- a cumulative hierarchy of Tarski universes, with lifts that compute;
- univalence and propositional resizing taken as variables in the
  context, not as rules.

Universe polymorphism and resizing rules come later, if at all. A
cubical branch is planned beside the ladder (owner decision,
2026-10-19): homotopy type theory with univalence that computes and
higher inductive types, in a Cartesian cubical type theory, while the
axiomatic route of D4 and D5 stays. The choice of theory is not final,
so the dependent ladder in [`system-map.md`](system-map.md) is arranged
so that each rung is useful whichever variant is chosen.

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
