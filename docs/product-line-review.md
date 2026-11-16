# Growing a family of formal systems: a literature review

What programming-language, proof-engineering and software-engineering
work says about the kind of thing Loquat is, a family of formal systems
grown by extension and a platform for comparing techniques, and about
the options for growing and maintaining it. Written 2026-11-13, from
three searches of the literature and Loquat's own evidence, including
the first three batches of the reuse pilot
(`experiments/cubical-reuse.md`, to `89d6e197`). Almost every source was seen through
its abstract or bibliographic record only; "Method and limits" at the
end says which, and what is unverified. Sterling and Angiuli's
normalization proof, FPOP, Rocqet and Product Lines of Theorems were
read in full (the four "Reading" sections below). It recommends; it decides
nothing. The decisions stay where `process/decisions.md` and
`plans/cubical-reuse.md` put them.

## Findings

1. **Loquat is a software product line of formal systems that also
   serves as an experiment platform.** Product-line engineering
   separates building the shared assets (domain engineering) from
   deriving each product (application engineering), and features,
   which a product adds, from alternatives, which replace one another.
   The vision's "Extension and variation" is that distinction. The
   experiment side descends from POPLmark and its successors, which
   compare techniques on fixed benchmarks.
2. **The literature agrees on the shape of the problem.** Copying a
   product and adapting it is cheap first and costly as variants and
   fixes multiply; the migration away from it is best made step by step
   from the existing copies; interactions between features are where
   modularity fails and need modules of their own; and proofs survive
   change when they are written against an interface rather than by
   computing on a representation.
3. **Every practical way of extending a syntax in Rocq closes it where
   a system is assembled.** Coq à la Carte generates the syntax of each
   composition with Autosubst 2 and composes its lemmas by commands; FPOP and its successor Rocqet
   compile families to ordinary modules; Product Lines of Theorems
   writes each feature's syntax with its recursion left open and ties
   the knot per product in a new inductive type, in plain Coq. Open encodings of the
   syntax itself (Meta-Theory à la Carte and its line) cost
   `-impredicative-set` or an indirect representation, and lose
   `inversion` and computation on constructors, the cost the reuse
   pilot is now measuring.
4. **Nothing proves normalization once for a set of type formers.**
   Frameworks that define a family once prove syntactic results
   (substitution, presuppositions, bidirectional typing) or semantic
   ones (initial models) for a whole class. The strongest shared
   normalization result, for multimodal type theory, is parameterized
   by a mode theory, not by type formers, and is on paper. Synthetic
   Tait computability argues connective by connective, which is the
   structure part (p4) of the reuse plan borrows; Sterling and
   Angiuli's cubical proof, read in full ("Reading" below), closes its
   per-connective constants only at the end, in one inductive type of
   normal forms.
5. **No mechanized family of dependent or cubical theories shares code
   across its members.** The largest modular metatheories found are
   for mini-ML variants and a 28-language monadic family; the
   graded-type-theory development is one closed syntax with
   parameters that switch rules on and off. Loquat's experiments on the cubical rungs would
   be new evidence either way.
6. **Reuse by agents has to be enforced.** In the one careful study
   found, lemmas that LLM provers "learned" for reuse were almost never
   reused. No study measures duplication in agent-written proof
   libraries. Loquat's duplicate check and its rule that a copy states
   what in its proofs changes are the kind of mechanism the evidence
   calls for.

The options that look best for Loquat, with the strength of their
evidence, are in "What this suggests for Loquat" below.

## What kind of thing Loquat is

**A product line.** Clements and Northrop describe a product line as a
set of products built from shared core assets under a planned process;
Pohl, Böckle and van der Linden split the work into domain engineering,
which builds the assets, and application engineering, which derives
each product. In Loquat's terms, `LibLogRel` and `LibCubical` are domain
assets and each rung is a product. Apel, Batory, Kästner and Saake's
text on feature-oriented product lines supplies the distinction the
vision draws: features extend a product, alternatives replace part of
it. Krueger names three ways a product line is adopted: proactive
(assets first), reactive (assets as needs arise) and extractive (assets
recovered from existing products). Loquat grew reactively, copying and
extracting after reviews; the reuse plan moves it to extractive for C2
to C5 and proactive for C6.

**An experiment platform.** POPLmark (Aydemir et al., 2005) set common
problems so that binder techniques could be compared; POPLmark Reloaded
(Abel et al., 2019) moved the benchmark to strong normalization by
Kripke logical relations, with solutions in Beluga, Coq and Agda; Felty,
Momigliano and Pientka's benchmarks state problems in a common format
with explicit properties of contexts. Loquat's experiments compare
techniques on its own systems rather than on external benchmarks, and
"Running comparisons well" below collects what these efforts learned.

**A proof library grown by agents.** Ringer, Palmskog, Sergey, Gligoric
and Tatlock's survey "QED at Large" is the general reference on proof
engineering, including reuse and evolution. Two features are new in
Loquat: its size (about 475,000 lines in four weeks) and its authorship
by unattended sessions.

## Ways to grow a family

Thüm, Apel, Kästner, Schaefer and Saake classify analyses of a product
line as **product-based** (check each product), **feature-based**
(check each feature alone) or **family-based** (check all products in
one pass), with combinations. Kästner, Apel and Kuhlemann contrast
**compositional** variability, where features are modules composed
into a product, with **annotative** variability, where one source is
marked and each product is cut from it; compositional modules suit
coarse additions, annotation suits fine changes such as a new case in
an existing function or proof. Schaefer and others' delta-oriented
programming adds **deltas** that may modify and remove, not only add.

The reuse plan's routes fit these terms:

| Route | In the literature's terms | Precedent | Keeps computation on constructors |
| --- | --- | --- | --- |
| Copy and adapt (today) | Clone-and-own; product-based | Industrial practice (Dubinsky et al.) | Yes |
| (b) functors, (c) records over an interface | Compositional; feature-product-based | Product Lines of Theorems; object algebras and finally tagless on the programming side | No: needs equation and inversion lemmas |
| (e) one source, generated copies | Annotative | Preprocessor-style product lines (Kästner et al.) | Yes |
| (f) one syntax under flags | Family-based | graded-type-theory, MetaRocq's checker flags | Yes, in one closed development |
| Open syntax by encoding | Compositional over open datatypes | Meta-Theory à la Carte, 3MT, GDTC | No |
| Families compiled to modules | Compositional with late binding | FPOP, Rocqet | Reportedly, through compilation to ordinary modules |
| Generated concrete syntax plus feature lemmas | Annotative syntax, compositional lemmas | Coq à la Carte | Yes |

No route wins in general. The literature's pattern is that approaches
which keep `inversion` produce a closed, concrete syntax at the point
where a product is assembled, and share lemmas stated over injections
or interfaces.

## Techniques available in Rocq 9.1

| Technique | Status for Loquat on 2026-11-13 | Cost |
| --- | --- | --- |
| Module types, functors, `Include` | In Rocq; route (b) of the pilot | Needs `Parameter Inline` so included definitions mention a rung's own constructors (pilot, batch 1); interface lemmas replace `cbn` |
| Records of operations | In Rocq; route (c) | Lemmas live under the library's names |
| dune rules generating `.v` files | In the build; route (e) | Generated files leave the source tree |
| Autosubst 2 output | Already carried by the D-ladder | Plain `.v`; the generator need not be a dependency |
| Rocq-Elpi `derive` (equality tests, induction principles, parametricity) | Rocq-Elpi 3.x supports Rocq 9.0 to 9.3 | New dependency, the owner's decision |
| MetaRocq | Releases for Rocq 9.1 | Heavy dependency |
| FPOP | Artifact pinned to Coq 8.15 and OCaml 4.13; read in full | Does not run on Rocq 9.1; cannot yet extend mutually inductive types, which Loquat's judgments are |
| Rocqet (FPOP's successor, PLDI 2025) | Read in full; repository public, builds with Coq 8.19.0, no licence file found | Not on Rocq 9.1; about 10 times plain Rocq's compile time; extends mutual inductive types |
| Coq à la Carte's modular syntax | The maintained Autosubst generator does not support it | Its idea is cheap; its toolchain is not available |
| Meta-Theory à la Carte, 3MT, Mendler-style induction | Coq developments | `-impredicative-set`, a change of foundation |
| GDTC | Coq development | Predicative, through containers; indirect types |
| Generic syntax with binding (Allais et al.; Fiore and Szamozvancev) | Agda | A Rocq port would be new work |
| Tealeaves (generic binder infrastructure) | Coq library, ITP 2023 and JAR 2025 | Rocq version unchecked |
| Ott, LNgen | Ott maintained, Rocq 9 support not stated; LNgen pinned to Coq 8.15, unmaintained | Generators of locally nameless boilerplate |

## Frameworks that define a family once

**Logical frameworks.** LF (Harper, Honsell and Plotkin), with Twelf,
Beluga and Abella, encode an object language as a signature and remove
much binder work; Beluga's first-class contexts remove substitution
lemmas even inside Kripke logical relations. They work one object
language at a time, their logical-relation examples are simply typed,
and none found carries a normalization proof of a dependent or cubical
theory. Using one would mean leaving Rocq.

**Theories as fragments of one theory.** Blanqui, Dowek, Grienenberger,
Hondet and Thiré define a theory U in the λΠ-calculus modulo theory and
fifteen fragments of it matching known systems. Their fragment theorem
says that a proof in U using only a fragment's symbols is a proof in
that fragment. The idea transfers without Dedukti: under route (f), a
conservativity lemma for each flag setting would give a smaller rung
back its own typing statements. It would not give it normalization or
decision statements, which in Dedukti come from confluence and
termination of rewriting.

**General type theories.** Bauer, Haselwarter and Lumsdaine define a
class of dependent type theories, with much of the work formalized in
Coq; Haselwarter and Bauer prove admissibility of substitution and
presuppositions for every finitary type theory, and inversion and
uniqueness of typing for every standard one, and name cubical type
theory as outside their class (p. 2, read in full on 2026-11-13);
Felicissimo proves a declarative and a bidirectional system
equivalent for a whole class. Uemura's framework gives initial models
and internal languages for a class that includes cubical type theory,
semantically; Isaev presents type theories algebraically; Kaposi and
Xie define second-order generalized algebraic theories; Bocquet,
Kaposi and Sattler show internal sconing suffices for canonicity and
normalization, proved per theory. None proves normalization or
decidability for a class, none is mechanized in Rocq at Loquat's scale,
and none covers contexts of dimensions and cofibrations. A small
experiment could restate D1 as a finitary signature and derive its
stability from the general theorem.

**Families with a shared metatheory in practice.**
- Multimodal type theory (Gratzer, Kavvos, Nuyts and Birkedal) takes
  its mode theory as a parameter; Gratzer proves normalization and
  injectivity of type constructors for every mode theory, and decidable
  type checking where equality of modalities is decidable, on paper, by
  synthetic Tait computability. It is the strongest result found of
  normalization proved once for a family.
- Sterling and Angiuli's normalization for cubical type theory argues
  connective by connective, with decidable equality and injectivity as
  corollaries, on paper.
- Iris (Jung, Krebbers et al.) and its semantic approach to type
  soundness (Timany, Krebbers, Dreyer and Birkedal) state each typing
  rule as a separate compatibility lemma, so the fundamental theorem
  only assembles them: a new type former is new lemmas. It suits
  Loquat's operational systems, not the dependent ladders, and would
  add the Iris library.
- graded-type-theory (Abel, Danielsson and Eriksson, ICFP 2023)
  parameterizes typing, usage and its logical relation by settings that
  switch rules and grade annotations on or off, which the theorems that
  need them take as hypotheses (pp. 3, 14, 21, 27–28; the paper calls
  them parameters). Its type formers were added by editing the one
  syntax (p. 9, footnote 8), and a new eliminator could force a change
  to an existing former's case of the logical relation (Remark A.5,
  p. 32). Read in full on 2026-11-13. It was extended to first-class universe levels with normalization
  and decidability (Danielsson, Favier and Kubánek, POPL 2026). It is
  the strongest mechanized precedent for route (f): one closed syntax,
  maintained and extended.

## Feature interaction

Apel and others classify interactions by how many features must be
present and how visible the effect is, and find that interactions
"counteract feature modularity". The literature's remedies:

- **Modules for each combination**: Product Lines of Theorems keeps
  files such as `Generic_Interface.v` for a pair of features; Batory
  and Börger compose theorem statements as well as proofs by feature.
- **A theorem per feature plus one per language**: 3MT splits type
  soundness this way across 28 languages.
- **Late binding**: FPOP and Rocqet let a derived family override
  members of the base.
- **Deltas** that modify, for statements that change rather than grow.

For Loquat the predicted hard interactions are the universe with each
former's code, since computability at the universe is defined by
recursion over codes, and Glue's boundary with each other former, which
gives every former's injectivity proof a glue case in Sterling and
Angiuli's proof ("Reading" below). In that proof Kan composition is a
field each former provides, so composition at Glue stays in Glue's own
module. Interactions of three
features, such as universe, Glue and circle, are where Apel's
classification expects shared parts to fail. Matichuk and others' study
of 15,018 Isabelle lemmas found proof size growing roughly with the
square of statement size, which suggests why statements that grow with
each former (inversion lemmas, canonical forms, normal forms) drive
cost; the study is on Isabelle and transfers only with care.

## Maintaining the family

- **Write proofs against interfaces.** Woos and others kept about 90
  invariants of their Raft verification maintainable by information
  hiding and by custom induction principles for recurring patterns. A
  rung could supply such principles, so that shared files call them
  instead of computing with `cbn` and `inversion`.
- **Let the interface change without breaking clients.** Hierarchy
  Builder (Cohen, Sakaguchi and Tassi) builds hierarchies whose
  structure can change through factories that build new interfaces from
  old ones; packed classes (Garillot and others) are its basis. If the
  `LibCubical` interface grows with each rung, factories are the
  pattern; HB itself would add Rocq-Elpi.
- **Proof repair has a narrow reach here.** PUMPKIN PATCH generalizes
  one example fix; PUMPKIN Pi carries proofs across type equivalences.
  Adding a constructor is not an equivalence, so neither carries a
  rung's proofs to its extension.
- **Recheck only what a change affects.** iCoq and piCoq select and
  parallelize the proofs a change affects, at the level of definitions
  and lemmas; sharing makes a change to a shared part recheck every
  rung, which these tools measure and reduce. Their Rocq 9.1 support is
  unchecked.
- **Manage the copies that remain.** Rubin, Czarnecki and Chechik give
  operators for working with cloned variants (find features, compare,
  merge); ECCO (Fischer and others) recovers which artifacts belong to
  which feature from existing variants; Antkiewicz and others describe
  levels of governance from ad hoc clones to an integrated platform,
  adopted step by step. The mapping study of Assunção and others finds
  weak tool support for any of this, and none for proofs.
- **Effort is measured in edits, not commits.** REPLica, which recorded
  a month of Coq users' work, found proofs rewritten constantly and the
  rewriting hidden by commits; Staples and others found effort roughly
  proportional to proof size across nine seL4 projects.

## Agents

Berlot-Attwell, Rudzicz and Si examined LEGO-Prover's released logs
and found no learned lemma reused twice: of over 20,000, one was
reused verbatim, once (Table 1, p. 2). With sharing between problems
removed, LEGO-Prover solved one problem fewer of twelve (Fig. 1,
p. 3), and TroVE's libraries were reused 3 times in 3,201 questions,
with accuracy no worse without them (Table 2, p. 4). The authors
suggest that self-correction drives the reported gains, a hypothesis
their ablation does not isolate (p. 3). They counted reuse in
solutions, not imports. Read in full on 2026-11-13. The follow-up
(arXiv 2504.03048, not read) found LEGO-Prover no better than simple
prompting once cost is counted. ProofOptimizer reports that
LLM-generated Lean proofs shrink by roughly half or more under
automated simplification, so line counts of agent-written proofs
overstate their content. No study found measures duplication or
maintenance cost in agent-written proof libraries. The lesson for
Loquat is that making shared parts available does not make sessions
use them: a rule and a check must.

## Running comparisons well

- **Fix the theorem and its statement across variants.** Every
  benchmark does; Loquat's experiment notes already require it.
- **Measure more than lines.** Lines are a fair proxy for effort within
  one team (Staples and others). Report the size of statements too,
  since proof size grows faster than statement size (Matichuk and
  others); compressed sizes blunt naming differences (Wiedijk's de
  Bruijn factor); say whether generated code is counted, on which
  Needle & Knot's reported 40% saving depends; record compile time,
  which Rocqet improved 81-fold over FPOP and which is about 10 times
  plain Rocq's under Rocqet; and record attempts
  per file, which commits hide (REPLica).
- **Record the analysis strategy.** Say whether a variant is checked
  per product, per feature or for the family (Thüm and others), so
  results can be compared across experiments.
- **Pitfalls.** POPLmark's discussion fixed on binders and neglected
  the rest; POPLmark Reloaded reports lessons that are hard to
  aggregate; the variant written second benefits from the first;
  maintenance is rarely measured at all.
- **Test rules before proving.** Klein and others modelled nine ICFP
  papers in PLT Redex and found mistakes in all nine; random testing of
  rules is cheap and needs no proof dependency.

## Reading: Sterling and Angiuli's normalization proof

Sterling and Angiuli, "Normalization for Cubical Type Theory", LICS
2021, arXiv 2101.11479v2, read in full (22 pages with the appendix) on
2026-11-13 for one question: which parts of the argument are per type
former and which are global. Page numbers are the PDF's.

**What is per former.** The proof closes a universe of *cubical
normalization structures* under each connective separately (Theorem
21, p. 9). A structure (Definition 19, p. 8) is a Kan computability
structure (homogeneous composition and coercion, Fig. 4, p. 8), the
normal form of the type, reflection of *stabilized neutrals* and
reification. Path, glue, Σ, Π and the circle each get one figure that
builds their structure from their components' (Figs. 6 to 11, pp. 9,
20, 21). Each figure also states, in a dashed box, the normal and
neutral forms its connective needs, as constants: the argument "only
needs constants of the kind listed to exist" (p. 8). Glue's Kan
operations are in glue's own structure, taken from Angiuli and others
and omitted (Fig. 7, p. 9). So in this proof Kan composition is a field
every connective provides, not an interaction between pairs of them.

**What is shared and independent of the formers.** The universe of
cofibrations and the locality condition (Construction 10, Definitions
11 and 12, Corollary 13, p. 7); the Kan structures' types (Fig. 4); the
stabilized neutrals, a neutral paired with computability data on its
"locus of instability" (Definition 18, p. 8), which is how path
application, `unglue` and the circle's neutrals are handled uniformly;
and the computability topos (Section IV).

**What is closed over all formers.**
- The normal and neutral forms are finally defined as one indexed
  quotient-inductive type with every connective's constructors (Fig.
  12, p. 22): the argument is written against per-connective constants
  and closed at the end.
- Decidability of equality of normal forms is by recursion over them
  (Lemma 56, p. 16), and idempotence of normalization by simultaneous
  induction on normal and neutral forms (Lemma 63, p. 19).
- Injectivity of type constructors (Theorem 43, p. 18) rests on
  injectivity of normal type constructors (Lemma 57, p. 17), proved by
  a predicate defined with a case for every normal type constructor.
  Glue is the subtle case: a normal glue type equals its component on
  its cofibration, so every other former's injectivity proof has a
  glue case. This is an interaction the reuse plan had not named:
  Glue's boundary with each other former.
- There is no fundamental lemma by induction over derivations. The
  syntax is the locally Cartesian closed category the signature
  generates (Section II), so a computability model aligned over it
  gives the interpretation directly (Theorem 21, p. 9). A
  mechanization over raw syntax and typing derivations, as Loquat's,
  has that induction instead: global, but assembly only.

**Universes are not covered.** The paper leaves out universes and says
the argument extends to cumulative univalent universes, because the
interval is tiny and glue is accounted for, with the projection of a
normal type from a structure of size α generalized over sizes β ≥ α
(Section I-D, p. 3). There is no worked construction, so C4's case
remains the experiment's main unknown.

*Correction of 2026-11-16* (owner's note of that day on part (p4)).
There is a worked construction: Sterling's thesis, *First Steps in
Synthetic Tait Computability* (CMU-CS-21-142, 2021), chapter 7, extends
the paper's proof to a cumulative hierarchy of univalent universes
((7.0∗1), PDF p. 159). It also shows that Glue's is not the only
boundary case of injectivity, as this review says below ("Injectivity
of type constructors", and finding 4's "with a glue case for every
former"): universes bring neutral types, and the predicate `isPi` has a
case at the lifted neutral type, `isPi(up⋄ₙ[φ](A, A_φ)) = ∃_ : φ.
isPi(A_φ)`, as at Glue (§7.2.2, PDF pp. 166–167). Part (p4) of
`plans/cubical-reuse.md` now cites the thesis for the universe part and
says how C4 meets that boundary.

**What this means for part (p4).**
- The per-former unit is a record: carrier, composition and coercion,
  normal form of the type, reflection and reification. That is an
  interface every former implements, which fits routes (b) and (c).
- Normal and neutral forms can be written per former against an
  interface and closed per rung as one concrete inductive type, the
  split suggested above from Coq à la Carte.
- The closed parts to expect, and to count separately from edits to
  existing modules, are the inductive type of normal forms, decidability
  of its equality, idempotence, injectivity with its glue case, and the
  fundamental lemma.
- The transfer is of structure, not proof. The paper works in the
  internal language of a topos with strict universes and realignment;
  Loquat's cubical rungs prove normalization by evaluation with fuel
  over raw syntax in Rocq. Loquat's experiment on cubical normalization
  (`experiments/cubical-normalization.md`) already took the stabilized
  neutrals from this paper.

## Reading: FPOP, family polymorphism for a proof assistant

Jin, Amin and Zhang, "Extensible Metatheory Mechanization via Family
Polymorphism", PACMPL 7 (PLDI 2023), article 172, 25 pages,
doi:10.1145/3591286, read in full on 2026-11-13 from a copy the owner
supplied, for the same question: what happens to an existing proof by
induction when a family adds a constructor. Page numbers are the
article's (172:n).

**The answer.** A derived family adds constructors to an inherited
inductive type (`FInductive tm += ...`) and must give the cases for
them in every inherited recursive function and proof by induction
(`FRecursion`, `FInduction`); leaving one out is a static error when
the family is checked (§3.1, p. 6). The base family's cases are
inherited without being redefined or rechecked (pp. 4, 12). So an
extension adds cases and edits nothing, as the reuse plan's
extensibility measure asks, but only for code written in FPOP's
extensible style from the start.

**The price, named by the authors as design challenges (§2, pp. 3–4).**
- *No definitional equality inside a family.* A recursive function
  over an extensible type cannot be unfolded inside the family, since a
  derived family may add cases. FPOP generates one propositional
  equation per case and a tactic, `fsimpl`, that rewrites with them
  (§3.2, p. 7); outside the family the function computes as usual.
  This is the cost the reuse pilot measured by hand: under route (b),
  `cbn` gave way to 52 computation rules supplied by each rung.
- *No `inversion`, `injection` or `discriminate`* on extensible types.
  FPOP generates a *partial recursor*, whose motive is an `option`
  type, from which it derives injectivity and disjointness of
  constructors with tactics `finjection` and `fdiscriminate` (§3.6, pp.
  9–10). For inversion lemmas, the case study found it lighter to let
  each derived family override the proof, treating the type as an
  ordinary inductive one; the plugin reruns the proof script in each
  derived family (§7, p. 20).
- *Soundness.* Late binding admits circular proofs; FPOP requires a
  field's typing context to be preserved in derived families (§3.4,
  p. 8).

**Composition and interactions.** Families compose as mixins (§3.5,
p. 9). Composing two extensions can create an obligation, which the
type checker enforces: products with iso-recursive types must handle
the product case of type-level substitution (§3.5, p. 9; §7, p. 20).

**How it compiles.** Each field becomes a Coq module parameterized by
the family so far; an extensible inductive type becomes a module type
declaring the type, its constructors, its partial recursor and their
equations as axioms; when the family is closed, a module instantiates
them with an ordinary inductive type and its recursor, and case
handlers compiled for a base family are reused without rechecking
(§4, pp. 10–13). `Print Assumptions` on a closed family shows that no
assumption is left (p. 13). This is route (b) of the reuse plan,
generated by a tool, with axioms in module types as (b) needs
`Parameter`.

**Limits (§5, pp. 13–14).** Mutually inductive and parameterized
inductive types are not yet extensible, indexed ones are; partial
recursors exist only for non-indexed types; recursion and induction on
extensible types cannot be nested. The case studies are small: a base
STLC family of about 360 lines and four extensions of 100 to 250 lines
each, and abstract interpreters (§7, pp. 19–21). The consistency and
canonicity of its core theory FMLTT are proved by a logical-relations
model (§6, p. 19).

**What this means for Loquat.**
- FPOP does not fit Loquat as it stands. Loquat's typing judgments are
  mutually inductive, which FPOP cannot yet extend, and the artifact
  runs on Coq 8.15 only.
- It confirms the pilot's main measurement as intrinsic: sharing code
  over a syntax that may grow loses computation on it, and the
  computation comes back as equations, one per case. FPOP generates
  them; Loquat's rows could be generated the same way, as the pilot
  already generated them by script.
- Two of its devices could be borrowed without the plugin: a partial
  recursor in the interface, from which a rung's injectivity and
  disjointness lemmas follow, in place of stating each one; and
  restating inversion lemmas per rung, over the rung's closed syntax,
  where they are short.
- Its related work confirms two of this review's claims from abstracts
  (§8, pp. 21–22): Meta-Theory à la Carte requires impredicative `Set`,
  and Keuchel and Schrijvers's generic data types avoid it.

## Reading: Rocqet, nested family polymorphism

Ebresafe, Zhao, Jin, Bright, Jian and Zhang, "Certified Compilers à la
Carte", PACMPL 9 (PLDI 2025), article 162, doi:10.1145/3729261, read in
the extended version (University of Waterloo technical report
CS-2025-02, 54 pages: the body, pp. 1–22, in full; the appendix's
formal model only in outline) on 2026-11-13 from a copy the owner
supplied. Its repository, <https://github.com/rocqetry/rocqet>, was
checked the same day at commit `da4683a` (2025-08-05).

**What it adds to FPOP.**
- *Nested families and traits.* Families nested in a family are
  themselves extension points, and every component is polymorphic in
  every family it is nested in; traits are mixins kept apart from
  families (§3, pp. 8–9). In the case study, a compiler pass and its
  correctness proof extend at once when the language they translate is
  extended (§2, pp. 4–7).
- *Mutual inductive types.* Extensible inductive types may be mutual,
  with mutual recursion and induction over them, and a derived family
  may add a new type to a mutual group (§3, p. 8). This lifts the FPOP
  limit that excluded Loquat's typing judgments.
- *The same price as FPOP.* Recursive functions over extensible types
  have no definitional equality inside a family; generated equations,
  `fsimpl` (now behaving like `simpl`) and `fconstructor` stand in
  (§3, p. 10). Composition can generate proof obligations, which the
  authors call feature interaction (§3, p. 9).
- *Checking.* Components compile once, to module types parameterized
  by every enclosing family, and are reused without rechecking (§4,
  pp. 11–15); the trusted base is Rocq and the correctness of the
  translation, with no trust in axiomatized definitions (p. 16).

**Measurements (§7, pp. 18–20).**
- On FPOP's STLC case study, Rocqet compiles all five extensions
  together 81 times faster than FPOP, and its time grows in proportion
  to the number of extensions (Fig. 9, p. 19).
- Against plain Rocq on CompCert's passes, compilation is about 10
  times slower (geometric mean), from about 2.4 times (Asmgen, 67 s
  against 160 s) to about 59 times (SimplExpr, 28 s against 1,680 s)
  (Table 1, p. 19).
  The extracted compiler runs about as fast as CompCert's (Table 2).
- Lines for a compiler extension: 361 to 2,668 in Rocqet, against an
  estimated 17,100 to 19,407 for a copy of the base compiler in plain
  Rocq, whose base is 16,739 lines (Rocqet's: 17,021) (Table 3, p. 20).
  The plain-Rocq figures are estimates the authors did not build.
- "Crafting a good base compiler does require foresight on possible
  extensions. Rocqet does not magically provide this foresight" (p. 6,
  note 3); most of the effort went into the base compiler (p. 18). An
  AI coding assistant handled much of the mechanical porting of
  CompCert's transformations (p. 18).

**Availability.** The README says Rocqet builds with Coq 8.19.0 and
OCaml 5.1.0, from source only; `rocqet.opam` pins `coq` to "18.9.1",
apparently a typo for 8.19.1. No licence file was found in the
repository.

**What this means for Loquat.**
- Rocqet is the only tool found that would extend Loquat's mutual
  typing judgments by adding cases, with checked exhaustiveness and no
  rechecking. Its Table 3 is the clearest measurement found of what
  copying costs against extending: an order of magnitude in lines.
- It is not usable now. It targets Coq 8.19, not Rocq 9.1; it would be
  a new dependency and a new source, both the owner's to approve, and
  without a licence it cannot pass Loquat's license gate; and its
  compile time is about ten times plain Rocq's.
- Two points carry over without it: extending a translation together
  with the language it translates, which matches Loquat's translations
  between systems; and the authors' own warning that the base must be
  designed for its extensions, which is the reuse plan's step of
  designing C6's shared parts before C6.

## Reading: Product Lines of Theorems

Delaware, Cook and Batory, "Product Lines of Theorems", OOPSLA 2011,
pp. 595–608, doi:10.1145/2048066.2048113, read in full on 2026-11-13
from a copy the owner supplied, for the question the FPOP and Rocqet
reports were wanted for: what happens to an existing proof by induction
when a feature adds a constructor. Page numbers are the proceedings'.

**The method, in plain Coq.**
- *Open recursion, closed per product.* A feature's syntax is an
  inductive type over a parameter standing for the final language's
  syntax (`Inductive e (e' : Set)`); the product defines its syntax as a
  new inductive type with one constructor wrapping each feature's,
  instantiating the parameter with itself (Fig. 12, p. 602). Typing and
  reduction rules range over the final syntax through an injection
  (p. 603).
- *Proofs by induction.* Each feature proves the cases for the rules
  and productions it introduces, against assumptions stated as
  `Variables`; the product starts "a new skeleton proof by induction"
  whose cases are discharged by the features' proofs (§5.1, p. 603;
  Fig. 16, p. 604). A feature's proof may use the induction hypothesis
  only on subterms or subderivations; custom induction schemes keep that
  check passing (p. 604).
- *Modifications.* Changes to existing rules go through variation
  points: empty productions, predicates that extend a rule's premises,
  relational holes that extend a judgment's signature, and functions
  that transform premises and conclusions, each with a default (empty,
  true, identity) (§4.1–4.3, pp. 600–601). Theorem statements carry the
  variation points too (Fig. 8, p. 601), and a proof assumes what it
  needs of them; those assumptions are the feature's interface, which
  every feature instantiating a variation point must prove (Lemma 5.2,
  p. 603).
- *Checking.* Each feature module is certified once; composing a
  product checks that its features' assumptions hold and the skeleton
  proofs that dispatch to them, without rechecking the features' proofs
  (p. 604–605). The whole product line certified in about the time of
  its base module (Fig. 18, p. 605). Composition was written by hand and
  is described as mechanizable (p. 605).

**Interactions.** Features compose by function composition, and a
product of features includes their interactions; of the O(2ⁿ)
interactions most are empty and most non-empty ones are pairwise
(§3.4, pp. 598–599). In the case study two of the three pairwise
interactions were non-empty (Fig. 17, p. 605):

| Module | Lines of Coq |
| --- | --- |
| cFJ (core) | 2,612 |
| Cast | 463 |
| Interface | 499 |
| Generic | 6,740 |
| Generic#Interface | 1,632 |
| Generic#Cast | 296 |

**Limits the authors name** (§7, pp. 605–606). A definition can be
extended only where it already has variation points and its recursion
was left open; anticipating them is domain analysis. An unanticipated
feature that changes the base widely, as Generic did, forces the base
to be refactored: variation points inserted, recursion opened, proofs
updated and assumptions added. A new feature can also break an existing
feature's assumptions; then the assumptions are weakened, or the new
feature supplies its own proof of the affected lemma.

**What this means for Loquat.**
- It is a fourth route for the reuse pilot beside (b), (c) and (e), and
  needs nothing but Rocq: each type former a feature module with the
  syntax's recursion open, each rung a new inductive type tying the
  knot, and proofs by induction as per-feature cases dispatched by a
  skeleton per rung. It is the split suggested above (concrete syntax
  per rung, shared lemmas over an interface) with a worked recipe.
  `inversion` works on each rung's syntax, through one extra layer of
  wrapping constructors.
- Loquat's extensions are of the widespread kind. Adding universes or
  cofibrations extends judgments' signatures (contexts with dimensions
  and cofibrations), the analogue of Generic's type-variable context,
  the largest module of the case study; variation points for them must
  be anticipated in C1's syntax, or C1 refactored once.
- Interaction modules were real and sizable: Generic#Interface was
  nearly two-thirds the size of the core. Expect such modules for the
  universe with each former's code and for Glue's boundary with each
  former.
- The evidence is one family of seven variants of Featherweight Java,
  proved type-safe by progress and preservation, in a 2011 Coq: no
  binders in types, no dependent types, no normalization. Whether the
  recipe carries a logical relation or a normalization proof across
  features is untested.

## What this suggests for Loquat

These are suggestions for the owner and for plans to take up; none
changes a standard or a plan by itself.

1. **Keep extracting step by step from the existing copies**, as part
   (p1) of the reuse plan does, and design C6's shared parts before C6
   (Krueger's extractive, then proactive). Evidence: moderate,
   industrial case studies.
2. **Try the split that keeps `inversion`: a closed, concrete syntax
   per rung at assembly, with shared lemmas over an interface.** Product
   Lines of Theorems gives a recipe in plain Coq ("Reading" above):
   syntax with its recursion open, a new inductive type per rung, and
   proofs by induction as per-feature cases dispatched by a skeleton per
   rung. It could be a fourth variant of the pilot. Evidence: moderate,
   consistent across Coq à la Carte, FPOP and Product Lines of Theorems,
   the last read in full; none on dependent theories or normalization.
3. **Have each rung supply induction and inversion principles** to the
   interface, so shared proofs call them instead of computing. The
   pilot's third batch (`experiments/cubical-reuse.md`, `89d6e197`)
   measured the cost this aims at: moving `ComGlueLaws.v` and
   `ComGlue.v` behind an interface took 84 `Parameter Inline` fields,
   52 of them computation rules that `cbn` had given for free, and broke
   even on lines (1,431 against 1,434 for the four copies) with build
   time within noise. Every further shared file that computes adds
   fields to every rung's row; principles supplied once per rung would
   bound that. Evidence: weak to moderate, one project (Woos and
   others), plus the pilot's measurement.
4. **Shape the normalization experiment (p4) on Sterling and Angiuli's
   structure** ("Reading" above): per former, a normalization structure
   (carrier, composition and coercion, normal form, reflection,
   reification) and its normal and neutral forms as constants, closed
   per rung as one inductive type. Expect the closed parts to be the
   normal forms' inductive type, decidability, idempotence, injectivity
   (with a glue case for every former) and the fundamental lemma, and
   the universe to be the main unknown. Evidence: strong on paper, read
   in full; no mechanized precedent, so p4 would be the first.
5. **For route (f)'s baseline, add a fragment lemma per flag setting**
   so smaller rungs keep their own typing statements, after Theory U.
   Evidence: the pattern is established; untested in Rocq.
6. **Experiments worth a budget:** measure `STLC`, `STLC_Scoped` and
   `STLC_NbE` against POPLmark Reloaded's published Coq solution;
   derive D1's stability from a general substitution theorem on a small
   finitary signature; and, if the owner accepts the dependency, try
   Rocq-Elpi `derive` on one rung's syntax.
7. **Add to the experiment notes' measures**: statement sizes,
   compressed sizes, whether generated code is counted, compile time,
   attempts per file, and the analysis strategy.
8. **Not suggested**: moving to a logical framework or to Dedukti
   (a change of foundation), encodings that need `-impredicative-set`,
   FPOP (no Rocq 9.1 support, no mutual inductive types) and, for now,
   Rocqet (Coq 8.19 only, no licence file, about 10 times plain Rocq's
   compile time). Rocqet is worth revisiting if it moves to Rocq 9 and
   states a licence.

## Method and limits

Three searches ran on 2026-11-13: product lines and proof engineering;
frameworks that define a family of type theories; modular metatheory
and the comparison of techniques. Each citation was checked against a
publisher page, a DOI record, DBLP or the authors' pages, and the most
consequential ones (Theory U, Rocqet, graded-type-theory's POPL 2026
extension, Thüm and others, Kästner and others, the library-learning
study) were checked again. The session's network did not reach arXiv,
most publisher full texts or several university hosts, so the papers'
claims here come from abstracts, records and search excerpts. GitHub
pages were read directly: FPOP's artifact, the maintained Autosubst
generator and Rocq-Elpi's releases. Sterling and Angiuli's paper was
read in full from a copy the owner supplied, as was Product Lines of
Theorems, whose reference list also gives the venue of Mulhern's "Proof
Weaving" (First Informal ACM SIGPLAN Workshop on Mechanizing
Metatheory, 2006). The FPOP paper and Rocqet's extended report were
read from copies the owner supplied, and Rocqet's repository was
checked on GitHub.

After the review, on 2026-11-13, seven more sources were read in full
from copies the owner supplied: Meta-Theory à la Carte, 3MT, GDTC, Coq
à la Carte, graded-type-theory's ICFP 2023 paper, Library Learning
Doesn't, and Haselwarter and Bauer (arXiv v1). Their entries here and
in `literature.md` were corrected from them, with page locators.

Unverified: the location, Coq version and licence of Bauer, Haselwarter
and Lumsdaine's formalization; Felicissimo's ESOP 2024 entry; the names
graded-type-theory's code gives its parameters (the paper describes
them; `README.agda` lists the code's differences); the journal follow-up of Rubin and Chechik; and whether iCoq, piCoq, Ott and Tealeaves
support Rocq 9.1. The mathlib paper's maintenance practices are not
summarized because they could not be checked.

## References

Product lines and their analysis
- Clements and Northrop, *Software Product Lines: Practices and
  Patterns*, Addison-Wesley, 2001.
- Pohl, Böckle and van der Linden, *Software Product Line Engineering*,
  Springer, 2005, doi:10.1007/3-540-28901-1.
- Apel, Batory, Kästner and Saake, *Feature-Oriented Software Product
  Lines*, Springer, 2013, doi:10.1007/978-3-642-37521-7.
- Batory, Sarvela and Rauschmayer, "Scaling Step-Wise Refinement", IEEE
  TSE 30(6), 2004, doi:10.1109/TSE.2004.23.
- Kästner, Apel and Kuhlemann, "Granularity in Software Product Lines",
  ICSE 2008, doi:10.1145/1368088.1368131.
- Schaefer, Bettini, Bono, Damiani and Tanzarella, "Delta-Oriented
  Programming of Software Product Lines", SPLC 2010,
  doi:10.1007/978-3-642-15579-6_6.
- Apel, Kolesnikov, Siegmund, Kästner and Garvin, "Exploring Feature
  Interactions in the Wild", FOSD 2013.
- Thüm, Apel, Kästner, Schaefer and Saake, "A Classification and Survey
  of Analysis Strategies for Software Product Lines", ACM CSUR 47(1),
  2014, doi:10.1145/2580950.
- Thüm, Schaefer, Kuhlemann and Apel, "Proof Composition for Deductive
  Verification of Software Product Lines", VAST 2011.
- Thüm, Schaefer, Hentschel and Apel, "Family-Based Deductive
  Verification of Software Product Lines", GPCE 2012,
  doi:10.1145/2371401.2371404.
- Batory and Börger, "Modularizing Theorems for Software Product Lines:
  The Jbook Case Study", J.UCS 14(12), 2008,
  doi:10.3217/jucs-014-12-2059.
- Delaware, Cook and Batory, "Fitting the Pieces Together", ESEC/FSE
  2009, doi:10.1145/1595696.1595733.
- Krueger, "Easing the Transition to Software Mass Customization", PFE
  2001, LNCS 2290.

Clones and migration
- Dubinsky, Rubin, Berger, Duszynski, Becker and Czarnecki, "An
  Exploratory Study of Cloning in Industrial Software Product Lines",
  CSMR 2013, doi:10.1109/CSMR.2013.13.
- Rubin, Czarnecki and Chechik, "Managing Cloned Variants: A Framework
  and Experience", SPLC 2013, doi:10.1145/2491627.2491644.
- Fischer, Linsbauer, Lopez-Herrejon and Egyed, "Enhancing Clone-and-Own
  with Systematic Reuse for Developing Software Variants", ICSME 2014,
  doi:10.1109/ICSME.2014.61.
- Antkiewicz et al., "Flexible Product Line Engineering with a Virtual
  Platform", ICSE 2014 Companion, doi:10.1145/2591062.2591126.
- Assunção, Lopez-Herrejon, Linsbauer, Vergilio and Egyed,
  "Reengineering legacy applications into software product lines",
  Empirical Software Engineering 22(6), 2017,
  doi:10.1007/s10664-017-9499-z.

Modular metatheory and boilerplate (see also `literature.md`,
"Extensibility and modular metatheory")
- Swierstra, "Data types à la carte", JFP 18(4), 2008,
  doi:10.1017/S0956796808006758.
- Oliveira and Cook, "Extensibility for the Masses", ECOOP 2012,
  doi:10.1007/978-3-642-31057-7_2.
- Carette, Kiselyov and Shan, "Finally tagless, partially evaluated",
  JFP 19(5), 2009, doi:10.1017/S0956796809007205.
- Delaware, Keuchel, Schrijvers and Oliveira, "Modular Monadic
  Meta-Theory", ICFP 2013, doi:10.1145/2500365.2500587.
- Keuchel, *Reusability for Mechanized Meta-Theory*, PhD thesis, Ghent
  University, 2018.
- Torrini and Schrijvers, "Reasoning about modular datatypes with
  Mendler induction", FICS 2015, doi:10.4204/EPTCS.191.13.
- Ebresafe, Zhao, Jin, Bright, Jian and Zhang, "Certified Compilers à
  la Carte", PACMPL 9 (PLDI 2025), article 162, doi:10.1145/3729261.
- Allais, Atkey, Chapman, McBride and McKinna, "A type and scope safe
  universe of syntaxes with binding", ICFP 2018,
  doi:10.1145/3236785; JFP 31, 2021, doi:10.1017/S0956796820000076.
- Fiore and Szamozvancev, "Formal Metatheory of Second-Order Abstract
  Syntax", POPL 2022.
- Dunn, Tannen and Zdancewic, "Tealeaves", ITP 2023,
  doi:10.4230/LIPIcs.ITP.2023.14.
- Schäfer, Tebbi and Smolka, "Autosubst", ITP 2015,
  doi:10.1007/978-3-319-22102-1_24; Stark, Schäfer and Kaiser,
  "Autosubst 2", CPP 2019.
- Keuchel, Weirich and Schrijvers, "Needle & Knot", ESOP 2016,
  doi:10.1007/978-3-662-49498-1_17.
- Sewell et al., "Ott", JFP 20(1), 2010, doi:10.1017/S0956796809990293.
- Tassi, "Deriving Proved Equality Tests in Coq-Elpi", ITP 2019,
  doi:10.4230/LIPIcs.ITP.2019.29.
- Sozeau et al., "The MetaCoq Project", JAR 64(5), 2020,
  doi:10.1007/s10817-019-09540-0.

Frameworks for families of theories
- Harper, Honsell and Plotkin, "A Framework for Defining Logics", JACM
  40(1), 1993, doi:10.1145/138027.138060.
- Harper and Licata, "Mechanizing metatheory in a logical framework",
  JFP 17(4–5), 2007, doi:10.1017/S0956796807006430.
- Cave and Pientka, "Mechanizing proofs with logical relations –
  Kripke-style", MSCS 28, 2018, doi:10.1017/S0960129518000154.
- Baelde et al., "Abella: A System for Reasoning about Relational
  Specifications", J. Formalized Reasoning 7(2), 2014.
- Blanqui, Dowek, Grienenberger, Hondet and Thiré, "A modular
  construction of type theories", LMCS 19(1), 2023, arXiv 2111.00543.
- Haselwarter and Bauer, "Finitary type theories with and without
  contexts", JAR 67, 2023, doi:10.1007/s10817-023-09678-y.
- Felicissimo, "Generic bidirectional typing for dependent type
  theories", arXiv 2307.08523.
- Uemura, "A general framework for the semantics of type theory", MSCS
  33(3), 2023, doi:10.1017/S0960129523000208.
- Isaev, "Algebraic Presentations of Dependent Type Theories", arXiv
  1602.08504.
- Kaposi and Xie, "Second-Order Generalised Algebraic Theories", FSCD
  2024, doi:10.4230/LIPIcs.FSCD.2024.10.
- Bocquet, Kaposi and Sattler, "For the Metatheory of Type Theory,
  Internal Sconing Is Enough", FSCD 2023,
  doi:10.4230/LIPIcs.FSCD.2023.18.
- Gratzer, Kavvos, Nuyts and Birkedal, "Multimodal Dependent Type
  Theory", LMCS 17(3), 2021; Gratzer, "Normalization for multimodal type
  theory", LICS 2022, doi:10.1145/3531130.3532398.
- Sterling, *First Steps in Synthetic Tait Computability*, PhD thesis,
  CMU-CS-21-142, 2021.
- Jung, Krebbers, Jourdan, Bizjak, Birkedal and Dreyer, "Iris from the
  ground up", JFP 28, 2018, doi:10.1017/S0956796818000151; Timany,
  Krebbers, Dreyer and Birkedal, "A Logical Approach to Type
  Soundness", JACM 71(6), 2024, doi:10.1145/3676954.
- Abel, Danielsson and Eriksson, "A Graded Modal Dependent Type Theory
  with a Universe and Erasure, Formalized", ICFP 2023,
  doi:10.1145/3607862; Danielsson, Favier and Kubánek, "Normalisation
  for First-Class Universe Levels", POPL 2026, doi:10.1145/3776645.

Proof engineering and maintenance
- Ringer, Palmskog, Sergey, Gligoric and Tatlock, "QED at Large", FnT
  PL 5(2–3), 2019, doi:10.1561/2500000045.
- Woos, Wilcox, Anton, Tatlock, Ernst and Anderson, "Planning for
  Change in a Formal Verification of the Raft Consensus Protocol", CPP
  2016, doi:10.1145/2854065.2854081.
- Cohen, Sakaguchi and Tassi, "Hierarchy Builder", FSCD 2020,
  doi:10.4230/LIPIcs.FSCD.2020.34; Garillot, Gonthier, Mahboubi and
  Rideau, "Packaging Mathematical Structures", TPHOLs 2009.
- Ringer, Yazdani, Leo and Grossman, "Adapting Proof Automation to
  Adapt Proofs", CPP 2018, doi:10.1145/3167094; Ringer, Porter,
  Yazdani, Leo and Grossman, "Proof Repair across Type Equivalences",
  PLDI 2021, doi:10.1145/3453483.3454033.
- Çelik, Palmskog and Gligoric, "iCoq", ASE 2017,
  doi:10.1109/ASE.2017.8115630; Palmskog, Çelik and Gligoric, "piCoq",
  ISSTA 2018, doi:10.1145/3213846.3213877.
- Staples et al., "Productivity for Proof Engineering", ESEM 2014;
  Matichuk et al., "Empirical Study Towards a Leading Indicator for Cost
  of Formal Software Verification", ICSE 2015,
  doi:10.1109/ICSE.2015.85.
- Ringer, Sanchez-Stern, Grossman and Lerner, "REPLica", CPP 2020.
- The mathlib Community, "The Lean Mathematical Library", CPP 2020,
  doi:10.1145/3372885.3373824.

Agents
- Berlot-Attwell, Rudzicz and Si, "Library Learning Doesn't: The
  Curious Case of the Single-Use 'Library'", NeurIPS 2024 MATH-AI
  workshop, arXiv 2410.20274; Berlot-Attwell et al., "LLM Library
  Learning Fails: A LEGO-Prover Case Study", arXiv 2504.03048.
- Gu, Piotrowski et al., "ProofOptimizer", arXiv 2510.15700.

Comparing techniques
- Aydemir et al., "Mechanized Metatheory for the Masses: The POPLmark
  Challenge", TPHOLs 2005, doi:10.1007/11541868_4.
- Abel, Allais, Hameer, Pientka, Momigliano, Schäfer and Stark,
  "POPLMark reloaded", JFP 29, 2019, doi:10.1017/S0956796819000170.
- Felty, Momigliano and Pientka, "Benchmarks for reasoning with syntax
  trees containing binders and contexts of assumptions", MSCS 28(9),
  2018, doi:10.1017/S0960129517000093; "The Next 700 Challenge
  Problems … Part 2", JAR 55, 2015, doi:10.1007/s10817-015-9327-3.
- Berghofer and Urban, "A head-to-head comparison of de Bruijn indices
  and names", LFMTP 2006, doi:10.1016/j.entcs.2007.01.018.
- Kaiser, Pientka and Smolka, "Relating System F and λ2", FSCD 2017,
  doi:10.4230/LIPIcs.FSCD.2017.21.
- Aydemir, Charguéraud, Pierce, Pollack and Weirich, "Engineering Formal
  Metatheory", POPL 2008, doi:10.1145/1328438.1328443.
- Klein et al., "Run Your Research", POPL 2012.
- Wiedijk, "The De Bruijn Factor", author's note.
