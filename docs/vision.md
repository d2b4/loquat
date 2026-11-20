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

## Extension and variation

How to build a system that adds type formers or rules to another, as
each cubical rung adds to the one below, is one of the techniques
Loquat compares, and the comparison starts from open designs. Here
"extends" has this wider sense; the narrower one of
[`standards/systems-and-layers.md`](standards/systems-and-layers.md),
a system over the same terms and judgments, is one case of it, and
that standard says what a system may import until it changes.

The question is the expression problem of Wadler's 1998 note, met in
proofs. A proof by induction is a function over an inductive type, and
for such functions a new case is the hard direction: a new type former
adds a case to every existing proof by induction over the syntax. The
literature (`literature.md`, "Extensibility and modular metatheory")
identifies the cost of copying a system and adapting it, which
product-line work calls clone-and-own: a fix is made once per copy,
and the copies drift apart. It proposes open designs instead: feature
modules, family polymorphism, and general theorems proved once for a
class of theories. None of these is standard practice in Rocq, where
the large developments keep one closed syntax and generate their
boilerplate, and the encodings that make syntax itself open are costly.

The aim is an extensible base, which in the owner's words (2026-11-16)
is "more a collection of features" than a strict ladder: systems
compose features, built as if there will be more systems than the
ones planned now.

Systems are related in two ways, which start from different defaults.

- **Extension.** A system that extends another starts from shared parts
  over an interface: what holds unchanged for it is reused, and it
  adds the parts of each proof that its new formers bring. Each system
  is closed where it is assembled, and there its headline theorems
  check that every case is covered. Where two features interact, such
  as a universe and the codes of each former, or Glue types and
  composition, the parts for the pair are a module of their own. A part
  that cannot be kept local is restated only as a boundary, after a
  library attempt, with the attempt's result in its plan
  (`standards/systems-and-layers.md`, "No new system or feature starts
  from a copy").
  Making the syntax itself open is a further experiment, not the
  default.
- **Variation.** A system that does the same thing another way, to
  compare a technique (`STLC_NbE` beside `STLC`), stays independent and
  may restate what it uses, as "Discovery over uniformity" asks; its
  experiment note records what it cost.

These are defaults that say where exploration starts, not settled
answers. A plan for a system that extends another and does not start
from shared parts says why. Closed designs have real strengths: one
syntax whose case analyses Rocq checks for coverage in one place,
simpler automation, and the practice of MetaRocq and LogRel-Coq. They
stay open to experiment like any other technique. Every design is
measured on what it costs, in lines, build time and the attempts the
sessions that write it need, and on how much existing work a new
system has to touch. The least powerful mechanism that captures the
reuse comes first: family polymorphism and open syntax are the
heaviest options. Extension also changes statements, not only cases:
inversion, canonical forms and the grammar of normal forms grow with
each former, and a larger system's theorems do not give the smaller
one's. A system assembled from shared parts owns the statements it
assembles; adopting one syntax for several systems, with flags, would
change what a system owns, and is for the owner to decide.

Parameters (below) remain the natural way to choose between options
within one system.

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
  flags work this way. Parameters suit options within one system; for
  extending a system, "Extension and variation" above says where to
  start.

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
  A system may also stay fully independent, which keeps variants
  cheap.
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

Checking the terms of another library against one of Loquat's
theories is a use Loquat builds toward and does not carry out. The
checking itself, and any exporter or translator of such terms, are
outside Loquat, and no probe of MetaRocq is run toward it (owner,
2026-11-16 and 2026-11-18). Extracting
a checker to OCaml would add a toolchain, so it is the owner's to
approve.
