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
  Error Analysis", PLDI 2024, doi:10.1145/3656456. Forward rounding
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
