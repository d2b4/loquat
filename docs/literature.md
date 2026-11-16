# Literature

The papers and developments Loquat draws on, grouped by the part of the
system map they serve. Each entry says what it offers here. Entries
marked "not yet read in full" are known from their abstracts or READMEs
only.

## Metatheory of dependent types

- **Abel, Öhman and Vezzosi**, "Decidability of Conversion for Type
  Theory in Type Theory", POPL 2018, doi:10.1145/3158111. A logical
  relation over an abstract equality interface, instantiated once
  declaratively and once algorithmically, gives normalization,
  injectivity and decidable conversion for MLTT with typed equality.
  The working hypothesis for map section 6.
- **LogRel-Coq**: Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
  "Martin-Löf à la Coq", CPP 2024, doi:10.1145/3636501.3636951, and
  <https://github.com/CoqHott/logrel-coq> (MIT). The Abel–Öhman–Vezzosi
  method in Rocq, without induction-recursion: one universe, Π, Σ,
  identity types, natural numbers; strong normalization and a checker
  proved sound and complete. The expected base for D1 and D2.
- **McTT**: Jang, Gaulin, Hu and Pientka, "McTT: A Verified Kernel for a
  Proof Assistant", ICFP 2025, doi:10.1145/3747511, and
  <https://github.com/Beluga-lang/McTT> (MIT). MLTT with a cumulative
  hierarchy, normalization by evaluation proved complete through a
  partial-equivalence model and sound through a Kripke logical relation,
  and an extracted checker.
- **`graded-type-theory`**: <https://github.com/graded-type-theory/graded-type-theory>
  (MIT, Agda). A graded dependent type theory with a level-indexed
  logical relation, decidable checking in any well-formed context, and
  two soundness theorems for its usage grades (erasure and a heap
  semantics). The reference for D3 and for map section 3.
- **The HoTT book**: Univalent Foundations Program, "Homotopy Type
  Theory: Univalent Foundations of Mathematics", 2013,
  <https://homotopytypetheory.org/book/>. Equivalences, univalence and
  propositional resizing, as D4 states them.
- **MetaRocq**: Sozeau, Forster, Lennon-Bertrand, Nielsen, Tabareau and
  Winterhalter, JACM 2025, doi:10.1145/3706056, and
  <https://github.com/MetaRocq/metarocq> (MIT). Rocq's own theory with
  untyped conversion; proves stability, confluence, subject reduction
  and principality syntactically, and assumes normalization. The
  reference for engineering patterns: feature flags that theorems
  name, one induction principle over the global environment, and a
  bidirectional system proved equivalent to the declarative one.
- **de Bruijn**, "Lambda Calculus Notation with Nameless Dummies",
  Indagationes Mathematicae 34(5), 1972. The nameless representation of
  bound variables that STLC and System T use.
- **Abadi, Cardelli, Curien and Lévy**, "Explicit Substitutions", JFP
  1(4), 1991. The σ-calculus laws behind de Bruijn representations.
- **Aydemir, Bohannon, Fairbairn, Foster, Pierce, Sewell, Vytiniotis,
  Washburn, Weirich and Zdancewic**, "Mechanized Metatheory for the
  Masses: The POPLmark Challenge", TPHOLs 2005. A shared benchmark for
  comparing binder representations and proof assistants on System
  F<: metatheory, and the best-known earlier comparison of this kind.
- **Schäfer, Tebbi and Smolka**, "Autosubst: Reasoning with de Bruijn
  Terms and Parallel Substitutions", ITP 2015, and **Stark, Schäfer and
  Kaiser**, "Autosubst 2: Reasoning with Multi-Sorted de Bruijn Terms
  and Vector Substitutions", CPP 2019. Generated σ-calculus laws for
  Rocq.
- **Aydemir, Charguéraud, Pierce, Pollack and Weirich**, "Engineering
  Formal Metatheory", POPL 2008. Locally nameless representation with
  cofinite quantification, one of the binder options.
- **Benton, Hur, Kennedy and McBride**, "Strongly Typed Term
  Representations in Coq", JAR 49(2), 2012. Intrinsically typed syntax
  in Rocq, another option.

## Simple types and polymorphism

- **Pierce**, *Types and Programming Languages*, MIT Press, 2002. The
  STLC specification, safety proof, canonical forms and type checker.
- **Pierce and Turner**, "Local Type Inference", TOPLAS 22(1), 2000.
  The bidirectional reading of type checking.
- **Gödel**, "Über eine bisher noch nicht benützte Erweiterung des
  finiten Standpunktes", Dialectica 12, 1958. System T: higher-type
  primitive recursion over the natural numbers.
- **Harper**, *Practical Foundations for Programming Languages*, 2nd
  ed., Cambridge University Press, 2016, chapters 9 to 11. The System T
  specification with products and sums, and its safety proof.
- **Wright and Felleisen**, "A Syntactic Approach to Type Soundness",
  Information and Computation 115(1), 1994. Safety as progress plus
  preservation.
- **Tait**, "Intensional Interpretations of Functionals of Finite Type
  I", JSL 32(2), 1967. Normalization by reducibility.
- **Pierce et al.**, *Software Foundations*, volume 2, chapter Norm.
  The arrangement of Tait's proof that STLC follows.
- **Girard, Lafont and Taylor**, *Proofs and Types*, 1989. Reducibility
  candidates for System F.
- **Wells**, "Typability and Type Checking in System F Are Equivalent and
  Undecidable", APAL 98, 1999. Why the map's System F row is
  Church-style: without type annotations, checking is undecidable.

## Graded, sensitivity and numerical error (not yet read in full)

- **Reed and Pierce**, "Distance Makes the Types Grow Stronger", ICFP
  2010, doi:10.1145/1863543.1863568. Fuzz: sensitivity by linear types,
  soundness as metric preservation, proved on paper with step-indexed
  logical relations.
- **Kellison and Hsu**, "Numerical Fuzz: A Type System for Rounding
  Error Analysis", PLDI 2024, PACMPL 8(PLDI), article 226,
  doi:10.1145/3656456, as the acmart metadata of arXiv 2405.04612v2's
  LaTeX source gives them (read 2026-11-12). Forward rounding
  error by a graded monad, with soundness proved on paper. A search on
  2026-10-17 found no mechanized soundness proof.
- **Kellison, Zielinski, Bindel and Hsu**, "Bean: A Language for
  Backward Error Analysis", PLDI 2025, doi:10.1145/3729324. Backward
  error by graded coeffects.
- **Boldo and Melquiond**, "Flocq: A Unified Library for Proving
  Floating-Point Algorithms in Coq", ARITH 2011. The floating-point
  model a NumFuzz row would use.

## Cost (not yet read in full)

- **Hoffmann, Aehlig and Hofmann**, "Multivariate Amortized Resource
  Analysis", POPL 2011; survey by Hoffmann and Jost, MSCS 32, 2022,
  doi:10.1017/S0960129521000487. Potentials on types.
- **Niu, Sterling, Grodin and Harper**, "A Cost-Aware Logical
  Framework", POPL 2022, arXiv:2107.04663. Cost as an effect inside a
  type theory, with work and span, mechanized in Agda.

## Communication (not yet read in full)

- **Wadler**, "Propositions as Sessions", ICFP 2012; JFP 24(2-3),
  2014. Classical processes: binary session types as the propositions
  of classical linear logic, with deadlock freedom from cut
  elimination. The `Session/` row follows its multiplicative and
  additive fragment.
- **Caires and Pfenning**, "Session Types as Intuitionistic Linear
  Propositions", CONCUR 2010. The first reading of session types as
  linear propositions, with session fidelity and deadlock freedom.
- **Scalas and Yoshida**, "Less is More: Multiparty Session Types
  Revisited", POPL 2019. Reports flaws in the classic multiparty safety
  proofs and gives a revised theory.
- **Tirore, Bengtson and Carbone**, "Multiparty Asynchronous Session
  Types: A Mechanised Proof of Subject Reduction", ECOOP 2025,
  doi:10.4230/LIPIcs.ECOOP.2025.31. Subject reduction for asynchronous
  multiparty session types, mechanized in Coq.

## Cubical type theory, toward C5 and C6

- **Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata**,
  "Syntax and models of Cartesian cubical type theory", MSCS 31 (2021),
  doi:10.1017/S0960129521000347, published version. The base of map
  section 7. Beyond C1 to C4 it gives strict natural numbers (§2.14,
  p. 451), suspensions (§2.15, p. 452), and identity types with J
  judgmental on `refl`, after Swan and Cohen et al. (§2.16,
  pp. 453–454). That section alone adds four cofibration rules:
  interprovable cofibrations are equal, and three that close
  cofibrations under conjunction (formation, introduction and
  elimination). Its Agda formalization postulates them (p. 456).
- **Swan**, "Identity Types in Algebraic Model Structures and Cubical
  Sets", arXiv 1808.00915v1. Identity types whose J computes
  definitionally, from a functorial choice of very good path objects
  (abstract and §1), in algebraic model structures and in cubical set
  models. It assumes cofibrations closed under finite union and
  containing both endpoint inclusions (p. 20). C5's identity type and
  its experiment start here.
- **Cohen, Coquand, Huber and Mörtberg**, "Cubical Type Theory: a
  constructive interpretation of the univalence axiom", arXiv
  1611.02108v1. The De Morgan cubical type theory, whose identity
  types follow Swan's idea (§9.1, p. 24 of the PDF), beside C5's
  Cartesian ones.
- **Swan**, "Separating Path and Identity Types in Presheaf Models of
  Univalent Type Theory", arXiv 1808.00920v3. Its Theorem 5.3 (p. 15)
  works with excluded middle in the metatheory, over presheaf
  assemblies on either of two pca's. It shows that no such category
  has all four of: cofibrations and an interval meeting the paper's
  general conditions, a univalent universe containing ℕ and closed
  under propositional truncation, a connected interval, and path types
  that are identity types. A reason for C5 to build its identity type
  apart from its path types.
- **Cavallo and Harper**, "Computational Higher Type Theory IV:
  Inductive Types", arXiv 1801.01568v3, 18 July 2018. A schema of
  indexed cubical inductive types (§3, p. 7), in a computational
  semantics over Cartesian cubes. Its examples include the torus
  (§7.2, p. 33), higher truncations (§7.4, p. 35), localization (§7.5,
  p. 35), and identity types as an indexed inductive family (§7.6,
  p. 36). The reference for C6, and another route to C5's identity
  type. Cavallo's thesis lists the published paper, "Higher inductive
  types in cubical computational type theory", PACMPL 3, POPL 2019,
  1:1–1:27, doi:10.1145/3290314, as its Part II's results; that
  version is unread.
- **Cavallo**, "Higher Inductive Types and Internal Parametricity for
  Cubical Type Theory", PhD thesis, Carnegie Mellon University,
  CMU-CS-21-100, February 2021. Part II (from p. 83) restates the
  schema for cubical type theory, allowing dependency and path types
  in recursive arguments. Its case studies are quotients and pushouts
  (§5.1, p. 95), truncations (§5.2, p. 102) and identity types (§5.3,
  p. 106), and general higher inductive types follow in Chapter 6
  (p. 111). The pages are the thesis's own, twelve less than the PDF's.
- **Coquand, Huber and Mörtberg**, "On Higher Inductive Types in
  Cubical Type Theory", arXiv 1802.01170v2. The De Morgan route to
  higher inductive types, beside C6's Cartesian one. It gives their
  semantics in cubical sets (§2, p. 3), with universes (§2.5, p. 8),
  and syntax for spheres, the torus, suspensions, propositional
  truncations and pushouts (§3.3, pp. 13–17).
- **Angiuli**, "Computational Semantics of Cartesian Cubical Type
  Theory", PhD thesis, Carnegie Mellon University, CMU-CS-19-127,
  September 2019. A computational semantics of Cartesian cubical type
  theory. Its Chapter 4 treats exact equality types (§4.4.4, p. 109),
  natural numbers (§4.4.7, p. 112), the circle (§4.4.8, p. 114) and
  universes (§4.4.12, p. 139). The pages are the thesis's own, eight
  less than the PDF's.

## Extensibility and modular metatheory (not yet read in full)

How a system's syntax and proofs can be extended without editing them:
the background to "Extension and variation" in `vision.md` and to
`plans/cubical-reuse.md`. Known from abstracts, project pages and
bibliographic records. [`product-line-review.md`](product-line-review.md)
reviews the wider literature on growing a family of formal systems:
product lines, frameworks for families of type theories, proof
maintenance and the comparison of techniques.

- **Wadler**, "The Expression Problem", note to the Java Genericity
  mailing list, 12 November 1998, unpublished,
  <https://homepages.inf.ed.ac.uk/wadler/papers/expression/expression.txt>.
  Names the problem of adding both new cases of a datatype and new
  operations over it without editing existing code and with static
  checking. Which direction is hard depends on the setting: with
  inductive types and functions over them, as in a proof assistant, a
  new case is the hard one, so a new type former adds a case to every
  existing proof by induction over the syntax; in object-oriented
  style a new operation is.
- **Delaware, Cook and Batory**, "Product Lines of Theorems", OOPSLA
  2011, pp. 595–608, doi:10.1145/2048066.2048113,
  <https://www.cs.purdue.edu/homes/bendy/PLoTs/index.html>. Proofs of a
  family of languages built from feature modules: each module is checked
  by Coq once, and a product checks only that its features' assumptions
  hold and the proofs that dispatch to them; a core Java calculus
  extended with casts, interfaces and generics, with modules for
  combinations of features (`Generic_Interface.v`). The model for
  closing a system where it is assembled, and for modules that handle an
  interaction of two features. Read in full: `product-line-review.md`,
  "Reading: Product Lines of Theorems".
- **Delaware, Oliveira and Schrijvers**, "Meta-Theory à la Carte", POPL
  2013, pp. 207–218, doi:10.1145/2429069.2429094, and its Coq framework
  MTC, <https://www.cs.purdue.edu/homes/bendy/MTC/index.html>. Open
  datatypes and proofs over them, composed from features, through
  extensible Church encodings of datatypes, which need Coq's
  `-impredicative-set` option, as the paper says (pp. 2–3): a change of
  foundation for Loquat, which builds with Rocq's predicative `Set`.
  Only the datatype encodings need it; its relations live in `Prop`.
  Its case study, 5 features and 6 languages (features about 1,100
  lines each, languages about 100, the framework about 2,500; p. 10),
  has no baseline of copied files, so it shows what the encodings cost,
  not what extensibility saves. Feature interactions are almost all
  inversion lemmas, discharged by tactics hooked into instance
  resolution (p. 10). Read in full on 2026-11-13. Its follow-up,
  **Delaware, Keuchel, Schrijvers and Oliveira**, "Modular Monadic
  Meta-Theory", ICFP 2013, doi:10.1145/2500365.2500587 (3MT), adds
  effects, keeps the encodings and so `-impredicative-set` (p. 2), and
  splits type soundness into a theorem per feature, one per set of
  effects and one per language (pp. 2, 6); read in full on 2026-11-13.
- **Keuchel and Schrijvers**, "Generic Datatypes à la Carte", WGP 2013,
  doi:10.1145/2502488.2502491, with a Coq development the paper gives
  at <https://github.ugent.be/skeuchel/gdtc> (p. 2; a github.com mirror
  is unverified). Replaces MTC's Church encodings with containers, so
  it needs no impredicative `Set`; its stated motives are
  impredicativity, adequacy and induction (p. 1). On MTC's case study,
  features average about 1,050 lines against MTC's 1,100 and the
  framework grows from about 2,500 lines to 3,500 (p. 8): near parity,
  not a saving. Container instances are written by hand and generic
  binding is future work (p. 10). Read in full on 2026-11-13.
- **Forster and Stark**, "Coq à la Carte: A Practical Approach to
  Modular Syntax with Binders", CPP 2020,
  <https://www.ps.uni-saarland.de/Publications/details/ForsterStark:2020:Coq.html>.
  Modular syntax with binders in Coq without complicated encodings: an
  extended Autosubst 2 (not the release whose output the D-ladder
  carries from LogRel-Coq in `AutoSubst/`) generates one flat inductive
  type per variant from features written with their recursion left open,
  and commands built on MetaCoq state and compose modular functions and
  lemmas (pp. 3–8); its examples prove preservation, weak head
  normalization and strong normalization for variants of mini-ML.
  Mini-ML takes about 625 lines, against 5,500 under MTC (pp. 12–13).
  The logical relations and fundamental lemmas of its strong
  normalization proof are modular per feature; anti-renaming for
  reduction is the one global lemma (Fig. 11, p. 11). Limits it states:
  no mutual recursion (p. 2), no new indices when a feature is added and
  unscoped syntax only (p. 14). Its repository names Coq 8.9.1 and a
  2019 MetaCoq. The closest prior design to route (g2), outside
  Loquat's mutual syntax. Read in full on 2026-11-13.
- **Jin, Amin and Zhang**, "Extensible Metatheory Mechanization via
  Family Polymorphism", PACMPL 7 (PLDI 2023), article 172,
  doi:10.1145/3591286. Families of definitions and proofs that derived
  families inherit and extend; a prototype Coq plugin (FPOP) compiles
  them into modules with hooks for extension, with STLC extended by
  products and by fixpoints as an example. Mutually inductive types are
  not yet extensible (§5), and recursive functions lose definitional
  equality inside a family, recovered as generated equations (§3.2);
  read in full: `product-line-review.md`, "Reading: FPOP, family
  polymorphism for a proof assistant". Its artifact is pinned to Coq
  8.15 and OCaml 4.13 (its README, read 2026-11-13), so it does not run
  on Rocq 9.1; its successor Rocqet ("Certified Compilers à la Carte",
  PLDI 2025, doi:10.1145/3729261) extends mutual inductive types but
  builds with Coq 8.19.0 and states no licence (checked 2026-11-13;
  `product-line-review.md`, "Reading: Rocqet"). Using either would add
  an external dependency, which is the owner's decision.
- **Bauer, Haselwarter and Lumsdaine**, "A general definition of
  dependent type theories", arXiv 2009.05539, with a Coq formalization
  of most of it. Defines a class of type theories and proves results
  for every member, so a rule added to a theory needs no new proof of
  them.
- **Haselwarter and Bauer**, "Finitary type theories with and without
  contexts", arXiv 2112.00539v1. Renaming, weakening, the admissibility
  of substitution and instantiation and presuppositivity, and for
  standard theories inversion and uniqueness of typing (pp. 21–28),
  proved once on paper for a class of theories that includes variants
  of Martin-Löf type theory and homotopy type theory, because each rule
  is a template with no context (p. 57). The kind of general theorem
  that could spare a new system its own stability proof, but the paper
  names cubical type theory as outside its class (p. 2) and leaves face
  formulas to future work (pp. 53–54). Its context-free form is
  implemented in Andromeda 2's nucleus, not mechanized (pp. 29, 54); the
  paper does not mention a Coq formalization. Read in full on
  2026-11-13.
- **Sterling and Harper**, "Logical Relations as Types: Proof-Relevant
  Parametricity for Program Modules", JACM 68, 2021,
  doi:10.1145/3474834, arXiv 2010.08599. Logical relations as a type
  theory of their own, through a phase distinction between syntax and
  semantics; with Sterling and Angiuli's normalization proof (arXiv
  2101.11479v2), the background to arguing normalization connective by
  connective, which part (p4) of `plans/cubical-reuse.md` tests.
- **Sterling**, *First Steps in Synthetic Tait Computability: The
  Objective Metatheory of Cubical Type Theory*, PhD thesis, Carnegie
  Mellon University, CMU-CS-21-142, October 2021. Chapter 7 extends
  Sterling and Angiuli's normalization proof to a cumulative hierarchy
  of univalent universes ((7.0∗1), PDF p. 159); its injectivity of Π's
  normal type constructor has boundary cases at the lifted neutral type
  and at Glue (§7.2.2, PDF pp. 166–167). Part (p4) of
  `plans/cubical-reuse.md` follows it for the universe. Chapter 7's
  opening and §7.2.2 read on 2026-11-16.
