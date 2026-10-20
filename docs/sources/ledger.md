# Source ledger

This ledger records where every file in `theories/` and `audit/` came
from, with one section per system and one row per file. The Kind column
takes one of three values:

- `written`: code written here that restates the definitions and proofs
  of the work in the Follows column.
- `adapted`: code translated from another development.
- `ported`: code copied from another development with renames only.

An `adapted` or `ported` row names the upstream commit in its Follows
column, and the source's notice is kept under `licenses/`
([`../standards/licensing.md`](../standards/licensing.md)).

## STLC

Simply typed λ-calculus with booleans. All files written here on
2026-10-18, following the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `STLC/Syntax.v` | written | Pierce, TAPL ch. 6 (indices), 8–9; de Bruijn 1972; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `STLC/Typing.v` | written | Pierce, TAPL fig. 3-1, 8-1, 9-1 |
| `STLC/Substitution.v` | written | The usual stability order, as in MetaRocq's PCUIC |
| `STLC/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `STLC/Determinism.v` | written | Software Foundations vol. 2, Smallstep and Norm |
| `STLC/Sigma.v` | written | σ-calculus composition laws |
| `STLC/Normalization.v` | written | Tait 1967, arranged as in Software Foundations vol. 2, Norm |
| `STLC/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `STLC/Checker.v` | written | Pierce, TAPL ch. 10; bidirectional reading of Pierce and Turner, TOPLAS 2000 |

## SystemT

Gödel's System T with products and sums. All files written here on
2026-10-18, following the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `SystemT/Syntax.v` | written | Gödel 1958; Harper, PFPL ch. 9–11; de Bruijn 1972; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `SystemT/Typing.v` | written | Harper, PFPL ch. 9–11, statics and eager dynamics |
| `SystemT/Substitution.v` | written | The usual stability order, as in `STLC/Substitution.v` |
| `SystemT/Safety.v` | written | Harper, PFPL ch. 9; Wright and Felleisen 1994 |
| `SystemT/Determinism.v` | written | Software Foundations vol. 2, Smallstep and Norm, as in `STLC/Determinism.v` |
| `SystemT/Sigma.v` | written | σ-calculus composition laws, stated for pointwise-equal composites |
| `SystemT/Normalization.v` | written | Tait 1967, arranged as in Software Foundations vol. 2, Norm |
| `SystemT/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `SystemT/Checker.v` | written | Pierce, TAPL ch. 10; bidirectional reading of Pierce and Turner, TOPLAS 2000 |

## STLC_Intrinsic

The intrinsically typed variant of STLC. All files written here on
2026-10-18, following the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `STLC_Intrinsic/Syntax.v` | written | Pierce, TAPL ch. 8–9; Altenkirch and Reus, CSL 1999; Benton, Hur, Kennedy and McBride, JAR 2012; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `STLC_Intrinsic/Safety.v` | written | Pierce, TAPL fig. 8-1, 9-1 and thm. 9.3.5; preservation by construction as in Altenkirch and Reus, CSL 1999 |
| `STLC_Intrinsic/Sigma.v` | written | σ-calculus composition laws, stated for pointwise-equal composites |
| `STLC_Intrinsic/Determinism.v` | written | Software Foundations vol. 2, Smallstep and Norm; Hedberg 1998 for the dependent-pair equalities |
| `STLC_Intrinsic/Normalization.v` | written | Tait 1967, arranged as in Software Foundations vol. 2, Norm |
| `STLC_Intrinsic/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `STLC_Intrinsic/Checker.v` | written | Pierce, TAPL ch. 10; elaboration into typed terms as in Altenkirch and Reus, CSL 1999 |

## STLC_Scoped

The scope-indexed variant of STLC, for the binder representation
experiment. All files written here on 2026-10-18, following the works
listed; no code adapted. Since 2026-10-19 it extends STLC, whose
syntax, typing, substitution and safety files it imports, and its
copies of those files are gone.

| File | Kind | Follows |
| --- | --- | --- |
| `STLC_Scoped/Syntax.v` | written | Pierce, TAPL ch. 8–9; well-scoped de Bruijn terms of Bird and Paterson, JFP 1999, and Altenkirch and Reus, CSL 1999; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `STLC_Scoped/Typing.v` | written | Pierce, TAPL fig. 3-1, 8-1, 9-1, with contexts as functions on the scope |
| `STLC_Scoped/Substitution.v` | written | The usual stability order, as in `STLC/Substitution.v` |
| `STLC_Scoped/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `STLC_Scoped/Determinism.v` | written | Software Foundations vol. 2, Smallstep and Norm |
| `STLC_Scoped/Sigma.v` | written | σ-calculus of Abadi, Cardelli, Curien and Lévy, as in `STLC/Sigma.v` |
| `STLC_Scoped/Normalization.v` | written | Tait 1967, arranged as in Software Foundations vol. 2, Norm |
| `STLC_Scoped/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `STLC_Scoped/Checker.v` | written | Pierce, TAPL ch. 10; Pierce and Turner, TOPLAS 2000 |

## STLC_NbE

The variant of STLC whose normalization is to be proved by
normalization by evaluation, for the normalization technique
experiment. All files written here on 2026-10-18, following the works
listed; no code adapted. Since 2026-10-19 it extends STLC, whose
syntax, typing, substitution and safety files it imports, and its
copies of those files are gone.

| File | Kind | Follows |
| --- | --- | --- |
| `STLC_NbE/Sigma.v` | written | σ-calculus of Abadi, Cardelli, Curien and Lévy, as in `STLC/Sigma.v`; the equations past `subst1` and `ren S` that STLC lacks |
| `STLC_NbE/Conversion.v` | written | Typed βη-equality after Harper and Pfenning, TOCL 2005, and Abel, habilitation thesis, 2013 |
| `STLC_NbE/ConvStability.v` | written | The usual stability order, as in `STLC/Substitution.v` |
| `STLC_NbE/Normal.v` | written | Normal and neutral forms after Berger and Schwichtenberg, LICS 1991, and Abel, habilitation thesis, 2013, ch. 2 |
| `STLC_NbE/Semantics.v` | written | Reflection and reification after Berger and Schwichtenberg, LICS 1991; Kripke function space after Altenkirch, Hofmann and Streicher, CTCS 1995 |
| `STLC_NbE/LogicalRelation.v` | written | Glueing relation of Altenkirch, Hofmann and Streicher, CTCS 1995, in the syntactic form of Abel, habilitation thesis, 2013, ch. 2 |
| `STLC_NbE/Normalization.v` | written | Berger and Schwichtenberg, LICS 1991; soundness as in Abel, habilitation thesis, 2013, ch. 2 |
| `STLC_NbE/Canonicity.v` | written | Canonicity from normal forms, as in Abel, habilitation thesis, 2013; canonical forms of Pierce, TAPL lemma 9.3.4 |
| `STLC_NbE/Checker.v` | written | As `STLC/Checker.v`: Pierce, TAPL ch. 10; Pierce and Turner, TOPLAS 2000; synthesis returns a derivation |

## SystemF

Church-style System F. All files written here on 2026-10-18, following
the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `SystemF/Syntax.v` | written | Girard 1972; Reynolds 1974; Pierce, TAPL ch. 23; de Bruijn 1972 for both sorts, as in the POPLmark challenge; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `SystemF/TypeSigma.v` | written | σ-calculus composition laws for types, stated for pointwise-equal composites |
| `SystemF/Typing.v` | written | Pierce, TAPL fig. 23-1, with shifted contexts for de Bruijn type variables |
| `SystemF/Substitution.v` | written | Type substitution, then term renaming and substitution, as in `SystemT/Substitution.v` |
| `SystemF/Safety.v` | written | Pierce, TAPL sec. 23.5; Wright and Felleisen 1994 |
| `SystemF/TermSigma.v` | written | σ-calculus composition laws for terms with two sorts of variable |
| `SystemF/LogicalRelation.v` | written | Girard 1972; Girard, Lafont and Taylor, Proofs and Types, ch. 14, in a call-by-value form |
| `SystemF/Normalization.v` | written | Girard 1972; Girard, Lafont and Taylor, Proofs and Types, ch. 14 |
| `SystemF/Consistency.v` | written | Reynolds, IFIP 1983 (parametricity); Girard, Lafont and Taylor, Proofs and Types, ch. 14 |
| `SystemF/Checker.v` | written | Pierce, TAPL ch. 10 and 23 |

## Linear

The multiplicative linear λ-calculus. All files written here on
2026-10-18, following the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `Linear/Syntax.v` | written | Girard 1987; Abramsky 1993; Walker, ATTAPL ch. 1; de Bruijn 1972; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `Linear/Sigma.v` | written | σ-calculus composition laws, as in `SystemT/Sigma.v` |
| `Linear/Typing.v` | written | Walker, ATTAPL ch. 1 (context splitting), multiplicative fragment |
| `Linear/Contexts.v` | written | Walker, ATTAPL ch. 1; insertion at an index written here |
| `Linear/Substitution.v` | written | Walker, ATTAPL ch. 1 (substitution lemma), at a de Bruijn index |
| `Linear/Safety.v` | written | Walker, ATTAPL ch. 1; Wright and Felleisen 1994 |
| `Linear/Bound.v` | written | Walker, ATTAPL ch. 1 (exact usage); Girard 1987 (multiplicative cut elimination shrinks proofs) |
| `Linear/Normalization.v` | written | Girard 1987, by the size decrease of `Linear/Bound.v` |
| `Linear/Checker.v` | written | Hodas and Miller 1994 (input/output contexts); Walker, ATTAPL ch. 1 |

## Graded

The graded λ-calculus over a semiring of grades. All files written here
on 2026-10-18, following the works listed; `graded-type-theory` is
followed, not adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Graded/Semiring.v` | written | McBride 2016; Atkey, LICS 2018; Orchard, Liepelt and Eades, ICFP 2019; the record and vectors it exports are in `LibGrades/Grades.v` |
| `Graded/Syntax.v` | written | Orchard, Liepelt and Eades, ICFP 2019; grades on terms as in `graded-type-theory`; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `Graded/Typing.v` | written | Orchard, Liepelt and Eades, ICFP 2019; Pierce, TAPL ch. 9 |
| `Graded/Usage.v` | written | The usage relation of `graded-type-theory` (Abel, Danielsson and Eriksson, ICFP 2023); Atkey, LICS 2018 |
| `Graded/Substitution.v` | written | The usual stability order, as in `SystemT/Substitution.v` |
| `Graded/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `Graded/Sigma.v` | written | σ-calculus composition laws, as in `SystemT/Sigma.v` |
| `Graded/Determinism.v` | written | Software Foundations vol. 2, Smallstep and Norm |
| `Graded/Normalization.v` | written | Tait 1967, arranged as in Software Foundations vol. 2, Norm |
| `Graded/UsageSubst.v` | written | The substitution lemma for usage of Atkey, LICS 2018, and of `graded-type-theory`; at an index as in `Linear/Substitution.v` |
| `Graded/Bound.v` | written | The usage subject reduction of `graded-type-theory` (Abel, Danielsson and Eriksson, ICFP 2023); Atkey, LICS 2018 |
| `Graded/UsageInference.v` | written | The usage inference of `graded-type-theory` (Abel, Danielsson and Eriksson, ICFP 2023) |
| `Graded/Checker.v` | written | The checker of `STLC/Checker.v`, with the usage inference of `Graded/UsageInference.v` |

## Fuzz

The terminating core of Fuzz, the sensitivity calculus. All files
written here on 2026-10-18, following the paper; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Fuzz/Grade.v` | written | Sensitivities of Reed and Pierce, ICFP 2010, over the standard library's canonical rationals `Qc` |
| `Fuzz/Syntax.v` | written | Reed and Pierce, ICFP 2010 (core without recursive types or sums); σ-calculus as in `Graded/Syntax.v` |
| `Fuzz/Typing.v` | written | Reed and Pierce, ICFP 2010; typing apart from sensitivity as in `Graded/Typing.v`; Pierce, TAPL ch. 9 |
| `Fuzz/Sensitivity.v` | written | Sensitivity annotations of Reed and Pierce, ICFP 2010, as a judgment over vectors as in `Graded/Usage.v`; sensitivities as an instance of `LibGrades/Grades.v`, whose vectors it uses |
| `Fuzz/Substitution.v` | written | The usual stability order, as in `Graded/Substitution.v` |
| `Fuzz/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `Fuzz/Sigma.v` | written | σ-calculus composition laws, as in `Graded/Sigma.v` |
| `Fuzz/Determinism.v` | written | Software Foundations vol. 2, Smallstep and Norm |
| `Fuzz/Normalization.v` | written | Tait 1967, arranged as in Software Foundations vol. 2, Norm |
| `Fuzz/Metric.v` | written | The metric on numbers and the scaled sums of distances of Reed and Pierce, ICFP 2010 |
| `Fuzz/Relation.v` | written | The metric relation of Reed and Pierce, ICFP 2010, without step indices |
| `Fuzz/Bound.v` | written | The metric preservation theorem of Reed and Pierce, ICFP 2010 |
| `Fuzz/SensInference.v` | written | The usage inference of `graded-type-theory`, as in `Graded/UsageInference.v` |
| `Fuzz/Checker.v` | written | The checker of `Graded/Checker.v` |

## Cost

The λ-calculus with a cost monad and step counting. All files written
here on 2026-10-18, following the papers; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Cost/Syntax.v` | written | Moggi, I&C 1991; the annotated monad of Danielsson, POPL 2008; graded monads after Katsumata, POPL 2014; `bind` carries the type it binds since 2026-10-20 |
| `Cost/Typing.v` | written | Danielsson, POPL 2008 (annotations bound ticks, may be weakened); Pierce, TAPL ch. 9 |
| `Cost/Substitution.v` | written | The usual stability order, as in `STLC/Substitution.v` |
| `Cost/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994; Danielsson, POPL 2008 |
| `Cost/Bound.v` | written | Soundness of the time annotations of Danielsson, POPL 2008 |
| `Cost/Sigma.v` | written | σ-calculus composition laws, as in `Fuzz/Sigma.v` |
| `Cost/Determinism.v` | written | Software Foundations vol. 2, Smallstep and Norm |
| `Cost/Normalization.v` | written | Tait 1967, arranged as in Software Foundations vol. 2, Norm; computation types after Lindley and Stark, TLCA 2005 |
| `Cost/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization), as in `STLC/Canonicity.v`; added 2026-10-20 |
| `Cost/Patterns.v` | written | Patterns of types with grades exact or bounded below, and their intersection, in the part of the meet of Pierce, TAPL ch. 16; added 2026-10-20 |
| `Cost/Checker.v` | written | Pierce, TAPL ch. 10 and 16 (synthesis, minimal types, the meet of conditional branches); added 2026-10-20 |

## AARA

Amortized resource analysis with linear potential, for a first-order
language. All files written here on 2026-10-18, following the papers;
no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `AARA/Syntax.v` | written | Hofmann and Jost, POPL 2003; Hoffmann, Aehlig and Hofmann, POPL 2011; de Bruijn operations as in `Linear/Syntax.v` |
| `AARA/Typing.v` | written | The linear potential typing of Hofmann and Jost, POPL 2003, as presented by Hoffmann, Aehlig and Hofmann, POPL 2011 |
| `AARA/Contexts.v` | written | The share relation of Hoffmann, Aehlig and Hofmann, POPL 2011; insertion as in `Linear/Contexts.v` |
| `AARA/Substitution.v` | written | Additivity of potential under sharing (Hoffmann, Aehlig and Hofmann, POPL 2011), for substitution of closed values |
| `AARA/Safety.v` | written | Soundness of Hofmann and Jost, POPL 2003, proved by preservation; Wright and Felleisen 1994 |
| `AARA/Bound.v` | written | The soundness theorem of Hofmann and Jost, POPL 2003, for every finite reduction sequence |
| `AARA/Sharing.v` | written | Enumeration of the share relation of Hoffmann, Aehlig and Hofmann, POPL 2011 |
| `AARA/Checker.v` | written | The checker of `STLC/Checker.v`, searching sharings and divisions of the bound |

## Session

Binary session types as classical processes. All files written here on
2026-10-18, following the papers; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Session/Syntax.v` | written | Wadler, Propositions as Sessions, ICFP 2012 (multiplicative and additive fragment); Caires and Pfenning, CONCUR 2010 |
| `Session/Typing.v` | written | The typing and cut reductions of Wadler, ICFP 2012, with contexts of endpoints split as in `Linear/Typing.v` |
| `Session/Contexts.v` | written | The splitting facts of `Linear/Contexts.v`, for contexts that are functions |
| `Session/Renaming.v` | written | Exchange and weakening for Wadler, ICFP 2012; linearity of the typing |
| `Session/Safety.v` | written | Preservation by cut reduction (Wadler, ICFP 2012); session fidelity of Caires and Pfenning, CONCUR 2010 |
| `Session/Progress.v` | written | Deadlock freedom as the top-level step of cut elimination (Wadler, ICFP 2012; Caires and Pfenning, CONCUR 2010); the two-valued model of classical linear logic |
| `Session/Checker.v` | written | The checker of `STLC/Checker.v`, splitting by free channels (linearity of the typing of Wadler, ICFP 2012) |
| `Session/RenamingSteps.v` | written | Renaming commutes with the cut reductions of Wadler, ICFP 2012, for well-typed processes |
| `Session/Hereditary.v` | written | A height-indexed hereditary normalization predicate for the top-level cut elimination of Wadler, ICFP 2012, closed under renaming |
| `Session/Normalization.v` | written | Top-level cut elimination (Wadler, ICFP 2012): every well-typed process reduces to one that is not a cut, by induction on the cut type and the heights |

## LibSteps

The library of facts about reduction sequences that hold for any
reduction relation, shared by STLC, SystemT, STLC_Intrinsic,
STLC_Scoped, SystemF, Graded, Fuzz and Cost, and since 2026-10-20
by Session. Written here on
2026-10-19 from the eight systems' identical copies; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `LibSteps/Steps.v` | written | Software Foundations volume 2, chapter Smallstep (Pierce et al.): transitivity of `clos_refl_trans_1n` and its closure under a function that preserves steps, moved from the systems' `Determinism.v` and `SystemF/Normalization.v`; `steps_step_value` for a deterministic relation, proved once for the `Determinism.v` of SystemT, Cost, Graded and Fuzz |

## LibGrades

The library of preordered semirings of grades and grade vectors,
shared by Graded and Fuzz. Written here on 2026-10-20, moved from
`Graded/Semiring.v`, whose vectors Fuzz had restated; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `LibGrades/Grades.v` | written | McBride 2016; Atkey, LICS 2018; Orchard, Liepelt and Eades, ICFP 2019: the `semiring` record and the vectors of `Graded/Semiring.v`, with `vtail` and `vof` from Graded's and Fuzz's inference and checker files |

## LibLogRel

The library of LogRel-Coq's files that do not mention terms, or that
are generic over them, shared by D1 to D5 and D2-W. The first eight
files below were written as part of D1 (section MLTT, whose common
changes apply to them) and moved here unchanged on 2026-10-19; the next
two were moved out of the five copies of `Syntax/Weakening.v` and
`Syntax/Sections.v` the same day, and `ContextAccess.v` out of the five
copies of `Syntax/Context.v`, made generic over the terms; the later
files were moved out of the five copies in the same way.
Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024),
<https://github.com/CoqHott/logrel-coq>, MIT, at commit
`9ca549d553bd41a6c00efb0655d23fa9a8dabd48` (2025-05-13); notice in
`licenses/LogRel-Coq.txt`. The Autosubst support files (`core.v`,
`unscoped.v`) come from Autosubst-OCaml, also MIT.

| File | Kind | Follows |
| --- | --- | --- |
| `LibLogRel/Utils.v` | adapted | LogRel-Coq `theories/Utils.v` at `9ca549d`: notations, pairs and sums in `Type`, reflexive transitive closure; packed PERs in `PackedPER.v` |
| `LibLogRel/Tactics.v` | adapted | LogRel-Coq `theories/Utils.v` at `9ca549d`: its tactics; `refold` extended by redefinition instead of the Smpl plugin, `fixme` axiom removed |
| `LibLogRel/PERTacticsUF.v` | adapted | LogRel-Coq `theories/PERTactics.v` at `9ca549d`, up to its module `PER`; Ltac2 ships with `rocq-core` |
| `LibLogRel/PERTactics.v` | adapted | The same file, its module `PER` |
| `LibLogRel/HoistLetIn.v` | adapted | LogRel-Coq `theories/Validity/ValidityTactics.v` at `9ca549d`, its module `HoistLetIn`, as the file's top level; moved from the three copies of `Validity/ValidityTacticsMore.v` in D1, D2 and D2-W on 2026-10-20, without its commented-out debugging lines |
| `LibLogRel/PackedPER.v` | adapted | LogRel-Coq `theories/Utils.v` at `9ca549d`: pairs with primitive projections and indexed partial equivalence relations, with their packed forms |
| `LibLogRel/AutoSubst/core.v` | adapted | LogRel-Coq `theories/AutoSubst/core.v` at `9ca549d`, the Autosubst 2 support library (Stark, Schäfer and Kaiser, CPP 2019) |
| `LibLogRel/AutoSubst/unscoped.v` | adapted | LogRel-Coq `theories/AutoSubst/unscoped.v` at `9ca549d`, the Autosubst 2 support library |
| `LibLogRel/AutoSubst/SubstNotations.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d`, its notations, instance and `Arguments` lines that mention no terms; moved from the five copies of `AutoSubst/Extra.v` on 2026-10-19 |
| `LibLogRel/Syntax/BasicAst.v` | ported | LogRel-Coq `theories/Syntax/BasicAst.v` at `9ca549d` |
| `LibLogRel/Syntax/RawWeakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d`: raw weakenings, their renamings and composition, without `_wk_id`; moved from the five copies of `Syntax/Weakening.v` on 2026-10-19, `wk_compose_compose` reproved without the systems' `asimpl` |
| `LibLogRel/Syntax/RenamingSections.v` | adapted | LogRel-Coq `theories/Syntax/Sections.v` at `9ca549d`, up to `section_wk`, and its instance `Ren1_sec`; moved unchanged from the five copies of `Syntax/Sections.v` on 2026-10-19 |
| `LibLogRel/Syntax/ContextAccess.v` | adapted | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d`, from `in_ctx` on; moved from the five copies of `Syntax/Context.v` on 2026-10-19, generic over the terms and their renaming, `in_ctx_inj`'s last step by `eauto` |
| `LibLogRel/Syntax/RenamingLaws.v` | written | Written here: a class of three renaming laws, after the lemmas Autosubst 2 generates (`extRen_term`, `rinstId'_term`, `renRen_term`) |
| `LibLogRel/Syntax/WellWeakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v`, `_wk_id` to `wk1_ren`, and `theories/Syntax/Sections.v`, from `section_wk` on, at `9ca549d`; moved from the five copies of `Syntax/Weakening.v` and `Syntax/Sections.v` on 2026-10-19, generic over the terms, their renaming and `RenamingLaws`, the proofs that used `asimpl` rewritten with the laws |
| `LibLogRel/Syntax/WellWeakeningLemmas.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d`: context access under weakenings and the rewriting equations that mention only contexts, weakenings and renaming; moved from the five copies of `Syntax/WeakeningLemmas.v` on 2026-10-19, generic over the terms, the proofs that used `asimpl` and `bsimpl` rewritten with the renaming laws |
| `LibLogRel/Syntax/SubstitutionLaws.v` | written | Written here: a class of five substitution laws, after the lemmas Autosubst 2 generates (`ext_term`, `varL'_term`, `instId'_term`, `rinstInst'_term`, `substSubst_term`), and a class relating the substitution and liftings Autosubst 2 generates to the generic operations |
| `LibLogRel/Syntax/SubstLemmas.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d`: the substitution equations that mention no term constructor but the variables; moved from the five copies of `AutoSubst/Extra.v` on 2026-10-19, generic over the terms, their variables written `ids`, and over the substitution and liftings Autosubst 2 generates for them, the proofs that used `asimpl` rewritten with the substitution laws |
| `LibLogRel/Syntax/WeakeningSubstLemmas.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d`: the rewriting equations on weakenings and substitution that mention no term constructor but the variables; moved from the five copies of `Syntax/WeakeningLemmas.v` on 2026-10-19, generic over the terms, their variables written `ids`, and over the substitution and lifting of renamings Autosubst 2 generates for them, the proofs that used `bsimpl` and `asimpl` rewritten with the renaming and substitution laws |
| `LibLogRel/JudgmentNotations.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d`, the judgment notations and `class`; moved from the five copies of `Notations.v` on 2026-10-19, each class, and `class`, taking the type of terms as a parameter |
| `LibLogRel/NotationsLogRel.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d`, the logical relation and validity notations; moved from `MLTT/NotationsLogRel.v` on 2026-10-19, and those for identity types from `MLTTSigmaId/NotationsLogRel.v` and `MLTTSigmaId_WeakJ/NotationsLogRel.v`, deleted, the same day |
| `LibLogRel/RenToWk.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the tactics `renToWk0` and `renToWk`; moved from the five copies of `GenericTypingRenToWk.v` on 2026-10-19, taking the renaming function and the lifting of renamings as arguments |
| `LibLogRel/GenericJudgments.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the judgments bundled with their side conditions (`TypeConvWf` to `TermRedWf`), `WellSubst`, `ConvSubst`, `ConvCtx`, `well_subst_ext`, `well_typed`, and `WellClass` to `ConvClass`, with `well_typed_well_formed` and `well_formed_well_typed`; moved from the five copies of `GenericTyping.v` and `GenericConsequences.v` on 2026-10-19, generic over the terms and their substitution, `well_subst_ext` proved from the substitution laws; `TypeRedWhnf`, `TermRedWhnf` and `RedClosureClass`, moved from the five copies of `GenericTyping.v` the same day, generic also over the normal-form predicates and the untyped reduction |
| `LibLogRel/LogRelPrelude.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Prelude.v` at `9ca549d`: the hint database `logrel`, `LRPack`, `LRPackAdequate`, `LRAdequate`, `WhRedTyRel`, `WhRedTm` and `WhRedTmRel`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms (the classes also over the normal-form predicates), the type of the reducibility relation written out in place of `RedRel` |
| `LibLogRel/LogRelNe.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Ne.v` at `9ca549d`: the records `neRedTy`, `neRedTmEq` and `NeNf.RedTmEq` and the lemma `NeNf.conv_`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe made an implicit argument, `NeNf.conv_` asking only the properties of typing and neutral conversion that mention no term constructor |
| `LibLogRel/LogRelPoly.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Poly.v` at `9ca549d`: the records `PolyRedPack`, `PolyRedPackAdequate`, `ParamTy` and `ParamRedTyPack`, the definitions `whred`, `outTy`, `whredL0` and `whredR0`, and the coercion from `ParamRedTyPack` to `PolyRedPack`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, their renaming, substitution and variables, the weak-head normal types made an implicit argument, the type of the reducibility relation written out in place of `RedRel` |
| `LibLogRel/LogRelUniverse.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` at `9ca549d`: `TypeLevel`, `TypeLevelLt`, `LtSubst`, `elim`, `ltInd`, the records `URedTy`, `URedTm` and `URedTmEq`, and `URedTy.wfCtx`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe and the weak-head normal types made implicit arguments, the type of the reducibility relation written out in place of `RedRel` |
| `LibLogRel/LogRelWhRedTy.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v`, `Ne.v`, `Nat.v` and `Empty.v` at `9ca549d`: `whredL` and `whredR` of `URedTy`, `neRedTy`, `NatRedTy` and `EmptyRedTy` and their instances of `WhRedTyRel`; moved from the copies of those files in D2 and D2-W on 2026-10-19, generic over the terms, with the normal-form constructors they use the class `WhTypeLaws`, written here |
| `LibLogRel/LogRelWhRedTm.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v`, `Ne.v`, `Empty.v` and `Helper.v` at `9ca549d`: `whred`, `whredL` and `whredR` of `URedTm`, `whredL` and `whredR` of `neRedTmEq`, `NeNf` and `EmptyRedTmEq`, and their instances of `WhRedTm` and `WhRedTmRel`; moved from the copies of those files in D2 and D2-W on 2026-10-19, generic over the terms, with the facts of normal forms they use the classes `WhRedLaws` and `WhTypeLaws` |
| `LibLogRel/LogRelWhRedTyHelper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d`: `whredL` and `whredR` of `PiRedTy`, `SigRedTy` and `IdRedTy` and their instances of `WhRedTyRel`; moved from the copies of `Helper.v` and `HelperSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the normal-form constructors they use the fields `isType_Prod`, `isType_Sig` and `isType_Id` of `WhTypeLaws` in `LogRelWhRedTy.v`, and the proofs written as terms |
| `LibLogRel/LogRelWhRedTmHelper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Pi.v`, `Sig.v`, `Id.v`, `Nat.v` and `Helper.v` at `9ca549d`: the access to weak-head normal forms of terms at Π, Σ, identity types and natural numbers (`whred`, `whredL`, `whredR`, `whnfL`, `whnfR` of `PiRedTmEq`, `SigRedTmEq`, `IdRedTmEq` and `NatRedTmEq`) and their instances of `WhRedTm` and `WhRedTmRel`; moved from the copies of those files and `HelperSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the normal-form constructors they use the class `WhTermLaws`, written here |
| `LibLogRel/LogRelEscape.v` | adapted | LogRel-Coq `theories/LogicalRelation/Escape.v` and `whredTyLR`, `whredTmLR` and `whredL_conv` of `theories/LogicalRelation/Induction.v` at `9ca549d`; moved from the copies of `Escape.v` and `Inversion.v` in D2 and D2-W on 2026-10-19, generic over the terms, with `escapeTy` and `escapeTm` proved from the access to weak-head normal forms of the whole relation |
| `LibLogRel/LogRelIrrelevanceSigId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d`, sections `IrrΣ` and `IrrId`; moved from the copies of `IrrelevanceSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms |
| `LibLogRel/LogRelInversion.v` | adapted | LogRel-Coq `theories/LogicalRelation/Induction.v` at `9ca549d`, `invLRTyEqL`, `invLREqL`, `invLREqL_whred` and `invLREqL_whred'`; moved from the copies of `Inversion.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the match on `isType` replaced by the heads `TypeHead` and the class `TypeHeadLaws`, and the tactic `invLRHead`, which rewrites the head by its law where the library cannot compute it; since 2026-10-19 `invLRHead` also rewrites the head of a neutral type found on the right of an equality, for transitivity |
| `LibLogRel/LogRelFold.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d`, section `LogRelRecFoldLemmas`; moved from the copies of `Def.v` in D2 and D2-W on 2026-10-19, generic over the terms |
| `LibLogRel/LogRelIrrelevance.v` | adapted | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d`, but its sections `IrrΣ` and `IrrId`; moved from the copies of `Irrelevance.v` in D2 and D2-W on 2026-10-19, generic over the terms, with `cumImpl`, `cum` and `irr` in a section of their own so that their universe instances are unchanged, and the inversion by `invLRHead` |
| `LibLogRel/LogRelSymmetryLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, the record `sym` and section `SymLemmas` up to `symNatRedTmEq`; moved from the copies of `SymmetryLemmas.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the record `sym` in a section of its own so that its universe instance is unchanged, and symmetry of conversion at a term former given by local hints; split from `LogRelSymmetry.v` on 2026-10-20 |
| `LibLogRel/LogRelSymmetrySigId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, sections `SymΣ` and `SymId`; moved from the copies of `SymmetryLemmas.v` in D2 and D2-W on 2026-10-19, generic over the terms, and split from `LogRelSymmetry.v` on 2026-10-20 |
| `LibLogRel/LogRelSymmetry.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, from `symLR_rec` to the end; moved from the copies of `Symmetry.v` in D2 and D2-W on 2026-10-19, generic over the terms; its cases are in `LogRelSymmetryLemmas.v` and `LogRelSymmetrySigId.v` since 2026-10-20 |
| `LibLogRel/TermFormerLaws.v` | written | Written here on 2026-10-19: the class `TermFormerLaws` of the laws of zero, successor and reflexivity that the proof of transitivity in LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` gets by inversion on concrete terms |
| `LibLogRel/LogRelTransitivityLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, section `TransitivityLemmas` without `transΣ` and `transId`; moved from the copies of `TransitivityLemmas.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the record `trans` in a section of its own so that its universe instance is unchanged |
| `LibLogRel/LogRelTransitivityLemmasSigId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, sections `transΣ` and `transId`; moved from the copies of `TransitivityLemmasSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the inversions on reflexivity by the laws of `TermFormerLaws.v` |
| `LibLogRel/LogRelTransitivity.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, from the end of `TransitivityLemmas` to `transLR`; moved from the copies of `Transitivity.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the inversions on zero and successor by the laws of `TermFormerLaws.v` and the heads of inversions rewritten by `invLRHead` |
| `LibLogRel/LogRelTransitivityConsequences.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, from `perLRTy` to the end; moved from the copies of `TransitivityConsequences.v` in D2 and D2-W on 2026-10-19, generic over the terms, with its instances local |
| `LibLogRel/LogRelReductionLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`, up to `redwfSubstTmEq`; moved from the copies of `ReductionLemmas.v` in D2 and D2-W on 2026-10-19, generic over the terms |
| `LibLogRel/LogRelReduction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`, from `redFwd` to the end; moved from the copies of `Reduction.v` in D2 and D2-W on 2026-10-19, generic over the terms |
| `LibLogRel/LogRelPi.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Pi.v` at `9ca549d`: `PiRedTyPack`, `PiRedTyAdequate`, `isLRFun`, `PiRedTmEq.appRed` and the records `PiRedTm` and `PiRedTmEq`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, Π, λ and application made implicit arguments, substitution and variables reached by instance resolution, the type of the reducibility relation written out in place of `RedRel` |
| `LibLogRel/LogRelEmpty.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Empty.v` at `9ca549d`: the records `EmptyRedTy` and `EmptyRedTmEq`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the empty type made an implicit argument |
| `LibLogRel/LogRelSig.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Sig.v` at `9ca549d`: `SigRedTyPack`, `SigRedTyAdequate`, `isLRPair` and the records `SigRedTm` and `SigRedTmEq`; moved from the copies in D2 and D2-W on 2026-10-19, generic over the terms, Σ, pairs and projections made implicit arguments, substitution and variables reached by instance resolution |
| `LibLogRel/LogRelId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Id.v` at `9ca549d`: the records `IdRedTyPack` and `IdRedTyAdequate`, `outTy`, the inductive `IdPropEq` and the record `IdRedTmEq`; moved from the copies in D2 and D2-W on 2026-10-19, generic over the terms, the identity type and reflexivity made implicit arguments |
| `LibLogRel/TermFormers.v` | written | one class per term former that a definition generic over the terms finds by instance resolution, so that the systems can write it with a universe instance; written on 2026-10-19 for the move of `Def.v`; `HasRel`, for variables, added on 2026-10-19 for the move of `ConvTermProperties`; `HasNatElim`, `HasEmptyElim` and `HasIdElim` added on 2026-10-19 for the move of `TypingProperties` |
| `LibLogRel/LogRelDef.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d`: the inductive `LR` and its closure by levels; moved from the copies in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`; the folding lemmas are in `LibLogRel/LogRelFold.v` since 2026-10-19 |
| `LibLogRel/LogRelHelper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d`: the records `PolyRed` and `ParamRedTy` with their conversions to and from the packs, `PiRedTy`, `SigRedTy`, `LRPi'` and `LRSig'`; moved from the copies in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`, substitution and variables reached by instance resolution |
| `LibLogRel/LogRelHelperId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d`: the record `IdRedTy` with its conversions to and from the packs, `IdRedTmEq`, `IdPropEq` and `LRId'`; moved from the copies of `HelperSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v` |
| `LibLogRel/LogRelInduction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Induction.v` at `9ca549d`: `LR_embedding`, the induction principles `LR_rect` to `LR_case_TyUr` and the tactics `indLR` and `caseLR`; moved from the copies of `Induction.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v` |
| `LibLogRel/WellTypedForms.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the inductives `isWfFun` and `isWfPair`; moved from the copies of `GenericTyping.v` in D1 (`isWfFun` only), D2, D2-W, D3 and D5 on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v` |
| `LibLogRel/SigIdTypeProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the classes `WfTypeProperties` and `ConvTypeProperties`, whose fields are the formation and conversion rules of Π, Σ and identity types; moved from the copies of `GenericTypingProperties.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v` |
| `LibLogRel/SigIdConvTermProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the class `ConvTermProperties`, less the fields of `ConvTermBaseProperties`; moved from the copies of `GenericTypingProperties.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers and variables found by instance resolution through `TermFormers.v`, the positive types an implicit argument |
| `LibLogRel/SigIdTypingProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the class `TypingProperties`, less the fields of `TypingBaseProperties`; moved from the copy of `GenericTypingProperties.v` in D2, which D2-W extends by one field, on 2026-10-19, generic over the terms, the term formers and variables found by instance resolution through `TermFormers.v`, `elimSuccHypTy` an implicit argument |
| `LibLogRel/SigIdConvNeuProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the class `ConvNeuProperties`, less the fields of `ConvNeuBaseProperties` and the case of J; moved from the copies of `GenericTypingBundle.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers and variables found by instance resolution through `TermFormers.v`, `elimSuccHypTy` an implicit argument |
| `LibLogRel/SigIdRedTermProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the class `RedTermProperties`, less the fields of `RedTermBaseProperties` and the reductions of J; moved from the copies of `GenericTypingBundle.v` in D2-W and, but for J's reductions, D2 on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`, `elimSuccHypTy` an implicit argument |
| `LibLogRel/SigIdGenericConsequences.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the lemmas `redtywf_wk` to `redtmwf_natElimZero` but `redtmwf_appwk`; moved from the copies of `GenericConsequences.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`, `elimSuccHypTy` an implicit argument, and the proofs by `gen_typing` written with the fields they use |
| `LibLogRel/SigIdGenericDerived.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the lemmas `ty_var0`, `wft_simple_arr`, `convty_simple_arr`, `ty_simple_app`, `convneu_simple_app`, `ty_id`, `ty_id'` and `wft_wk1`; moved from the copies of `GenericDerived.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`, the simple arrow and the identity function written out, and the proofs by `gen_typing`, `renToWk` and `asimpl` written with the lemmas they use |
| `LibLogRel/LogRelNat.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Nat.v` at `9ca549d`: the record `NatRedTy`, the mutual inductive `NatRedTmEq` and `NatPropEq`, and their schemes; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, ℕ, zero and successor made implicit arguments; `NatRedEqInduction`, a headline theorem, stays in each system |
| `LibLogRel/GenericProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: `WfContextProperties` and its hints, generic over the terms; moved from the copies of `GenericTypingProperties.v` and `GenericTypingBundle.v` in D1, D2, D2-W, D3 and D5 on 2026-10-19; the meta-conversion lemmas `typing_meta_conv` to `redtmwf_meta_conv_ty`, moved from the copies of `GenericConsequences.v` the same day |
| `LibLogRel/GenericDeterminism.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the lemmas `redtm_whnf` to `whredtm_whnf` but the headline theorem `redtmwf_det`; moved from the copies of `GenericDeterminism.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the weak-head normal forms and the untyped reduction; the class `WhRedLaws` of the facts of untyped reduction they use is written here |
| `LibLogRel/NormalisationDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d`: the record `normalising`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the reduction and the weak-head normal forms made implicit arguments |
| `LibLogRel/PropertiesDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/PropertiesDefinition.v` at `9ca549d`: the classes `TypeReductionComplete`, `ConvNeutralConv`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the normal-form predicates, the reduction and deep normalisation made implicit arguments |
| `LibLogRel/RedTypeProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the class `RedTypeProperties` and the lemmas `tyr_wf_l`, `redty_red`, `redtywf_red`, `redtywf_refl` and `redtywf_trans`; moved from the copies of `GenericTypingBundle.v` and `GenericConsequences.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe and the untyped reduction made implicit arguments |
| `LibLogRel/ConvNeuBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the fields of `ConvNeuProperties` that mention no term constructor, made the class `ConvNeuBaseProperties`; moved from the copies of `GenericTypingBundle.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the neutral-term predicate made an implicit argument |
| `LibLogRel/TypingBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the fields of `WfTypeProperties` and `TypingProperties` that mention no term constructor but the universe, made the classes `WfTypeBaseProperties` and `TypingBaseProperties`; moved from the copies of `GenericTypingProperties.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe made an implicit argument |
| `LibLogRel/ConvTypeBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the fields of `ConvTypeProperties` that mention no term constructor but the universe, made the class `ConvTypeBaseProperties`; moved from the copies of `GenericTypingProperties.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe made an implicit argument |
| `LibLogRel/ConvTermBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the fields of `ConvTermProperties` that mention no term constructor, made the class `ConvTermBaseProperties`; moved from the copies of `GenericTypingProperties.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms |
| `LibLogRel/RedTermBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: the fields of `RedTermProperties` that mention no term constructor, made the class `RedTermBaseProperties`, and the lemmas `tmr_wf_l`, `redtm_red`, `redtmwf_red`, `redtmwf_refl` and `redtmwf_trans`; moved from the copies of `GenericTypingBundle.v` and `GenericConsequences.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the untyped reduction made an implicit argument |

## MLTT

D1, the core of Martin-Löf type theory: Π with η, one universe, natural
numbers and the empty type. Adapted from LogRel-Coq (Adjedj,
Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP
2024), <https://github.com/CoqHott/logrel-coq>, MIT, at commit
`9ca549d553bd41a6c00efb0655d23fa9a8dabd48` (2025-05-13), read on
2026-10-18; notice in `licenses/LogRel-Coq.txt`. Common changes: Σ
types and identity types are removed; the Smpl plugin, which the pinned
libraries do not include, is replaced by redefining the refolding
tactic; the deprecated `fixme` axiom of `Utils.v` is removed; imports
use `Stdlib` for Rocq 9.1; and files over 250 lines are split, so one
upstream file may have several rows. The upstream Autosubst support
files (`core.v`, `unscoped.v`) come from Autosubst-OCaml, also MIT.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTT/AutoSubst/Ast.v` | adapted | LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` (generated by Autosubst 2), terms to the identity law; Σ and identity constructors removed |
| `MLTT/AutoSubst/AstExt.v` | adapted | The same file, extensionality and composition of renamings |
| `MLTT/AutoSubst/AstComp.v` | adapted | The same file, the remaining compositions |
| `MLTT/AutoSubst/AstLaws.v` | adapted | The same file, the σ-calculus laws |
| `MLTT/AutoSubst/AstNotations.v` | adapted | The same file, instances, notations and `asimpl`; module wrapper removed |
| `MLTT/AutoSubst/Extra.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d`; the Σ substitution lemma removed; the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19 |
| `MLTT/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTT/Notations.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d`, the judgment notations; logical relation and validity notations left out; the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class` |
| `MLTT/Syntax/NormalForms.v` | adapted | LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d`, without the Σ and identity forms |
| `MLTT/Syntax/NormalFormsRen.v` | adapted | The same file, its renaming lemmas |
| `MLTT/Syntax/Weakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d`: the renaming laws of the terms, `wk1` named for them, `fold_wk_ren` to `wk_up_ren`; the weakenings are in `LibLogRel/Syntax/WellWeakening.v` since 2026-10-19 |
| `MLTT/Syntax/WeakeningSimpl.v` | adapted | The same file, normal forms under weakening and `bsimpl` |
| `MLTT/Syntax/WeakeningLemmas.v` | adapted | The same file, rewriting equations that mention term constructors (context access and the rest in `LibLogRel/Syntax/WellWeakeningLemmas.v`, and the equations on weakenings and substitution in `LibLogRel/Syntax/WeakeningSubstLemmas.v`, since 2026-10-19), without those for Σ and identity types |
| `MLTT/Syntax/UntypedReduction.v` | adapted | LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d`, reduction and determinism, without projections and J |
| `MLTT/Syntax/UntypedReductionLemmas.v` | adapted | The same file, stability under renaming and congruence lemmas |
| `MLTT/Syntax/All.v` | ported | LogRel-Coq `theories/Syntax/All.v` at `9ca549d`, listing the split files |
| `MLTT/DeclarativeTyping.v` | adapted | LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d`, the five mutual judgments, without the Σ and identity rules |
| `MLTT/DeclarativeInstances.v` | adapted | The same file, typed reduction, neutral conversion and the instances |
| `MLTT/DeclarativeInduction.v` | adapted | The same file, the induction principle and generation |
| `MLTT/Examples.v` | written | The declarative rules of LogRel-Coq, as adapted here |
| `MLTT/GenericTyping.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`, the generic definitions; `isWfPair` removed; since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v`; since 2026-10-20 a hint gives the universe as `HasU`, as D2's does |
| `MLTT/GenericTypingProperties.v` | adapted | The same file, the property classes for contexts, types, typing and conversion, without Σ and identity types; since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v`, and the fields of `WfTypeProperties`, `TypingProperties`, `ConvTypeProperties` and `ConvTermProperties` that mention no term constructor but the universe are the classes `WfTypeBaseProperties` and `TypingBaseProperties` in `LibLogRel/TypingBaseProperties.v`, `ConvTypeBaseProperties` in `LibLogRel/ConvTypeBaseProperties.v` and `ConvTermBaseProperties` in `LibLogRel/ConvTermBaseProperties.v`, named here for the terms |
| `MLTT/GenericTypingBundle.v` | adapted | The same file, the classes for neutral conversion and reduction, the bundle and its hints; since 2026-10-19 `RedTypeProperties` is in `LibLogRel/RedTypeProperties.v`, and the fields of `ConvNeuProperties` and `RedTermProperties` that mention no term constructor are the classes `ConvNeuBaseProperties` and `RedTermBaseProperties` in `LibLogRel/ConvNeuBaseProperties.v` and `LibLogRel/RedTermBaseProperties.v`, all named here for the terms |
| `MLTT/GenericTypingRenToWk.v` | adapted | The same file, the `renToWk` tactic; since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v`, applied here to the terms' `ren_term` and `upRen_term_term` |
| `MLTT/GenericConsequences.v` | adapted | The same file, meta-conversion and well-typed reduction; since 2026-10-19 `well_typed_well_formed` and `well_formed_well_typed` are in `LibLogRel/GenericJudgments.v`; the meta-conversion lemmas are in `LibLogRel/GenericProperties.v`; the lemmas on well-formed reduction that need only `RedTypeProperties` or `RedTermBaseProperties` are in `LibLogRel/RedTypeProperties.v` and `LibLogRel/RedTermBaseProperties.v`; since 2026-10-20 `redtywf_wk`, `redtywf_term`, `redtmwf_wk`, `redtmwf_conv`, `convty_wfexp` and `convtm_wfexp` are abbreviations of `LibLogRel/SigIdGenericConsequences.v`'s |
| `MLTT/GenericDerived.v` | adapted | The same file, derived rules for arrows, identity and composition; the section's local hints restated; since 2026-10-20 `wft_wk1` is an abbreviation of `LibLogRel/SigIdGenericDerived.v`'s |
| `MLTT/GenericDerivedComp.v` | adapted | The same file, conversion of compositions, η and congruence of abstraction |
| `MLTT/GenericDeterminism.v` | adapted | The same file, determinism of typed reduction; `isWfPair_isPair` removed; since 2026-10-19 the lemmas `redtm_whnf` to `whredtm_whnf` but `redtmwf_det` are in `LibLogRel/GenericDeterminism.v`, and the instance `WhRedLaws_term` is written here |
| `MLTT/TypingProperties/DeclarativeProperties.v` | adapted | LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d`, stability under weakening, without the Σ and identity cases |
| `MLTT/TypingProperties/DeclarativeBoundaries.v` | ported | The same file, boundaries and typed reduction |
| `MLTT/TypingProperties/WeakDeclarativeInstance.v` | adapted | The same file, the weak declarative instance of the generic interface, without the Σ and identity cases |
| `MLTT/TypingProperties/Examples.v` | written | The generic interface of LogRel-Coq, as adapted here |
| `MLTT/GenericAll.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: re-exports the files that one is split into |
| `MLTT/LogicalRelation/Definition/Prelude.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Prelude.v` at `9ca549d`, without the hint database `logrel`, `LRPack`, `LRPackAdequate`, `LRAdequate`, `WhRedTyRel`, `WhRedTm` and `WhRedTmRel`, which are in `LibLogRel/LogRelPrelude.v` since 2026-10-19; the classes are named here by abbreviations |
| `MLTT/LogicalRelation/Definition/Universe.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` at `9ca549d`; since 2026-10-19 the levels, the records `URedTy`, `URedTm` and `URedTmEq`, and `URedTy.wfCtx` are in `LibLogRel/LogRelUniverse.v`, and the records are named here by abbreviations |
| `MLTT/LogicalRelation/Definition/Ne.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Ne.v` at `9ca549d`; since 2026-10-19 the records `neRedTy`, `neRedTmEq` and `NeNf.RedTmEq` and the lemma `NeNf.conv_` are in `LibLogRel/LogRelNe.v`, and `neRedTy` is named here by an abbreviation |
| `MLTT/LogicalRelation/Definition/Poly.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Poly.v` at `9ca549d`; since 2026-10-19 its packs are in `LibLogRel/LogRelPoly.v`, which this file re-exports |
| `MLTT/LogicalRelation/Definition/Pi.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Pi.v` at `9ca549d`; since 2026-10-19 its definitions are in `LibLogRel/LogRelPi.v`, which this file re-exports, and they are named here by abbreviations |
| `MLTT/LogicalRelation/Definition/Nat.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Nat.v` at `9ca549d`; since 2026-10-19 its record `NatRedTy`, the inductive `NatRedTmEq` and `NatPropEq` and their schemes are in `LibLogRel/LogRelNat.v`, which this file re-exports, and they are named here by abbreviations |
| `MLTT/LogicalRelation/Definition/Empty.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Empty.v` at `9ca549d`; since 2026-10-19 its records are in `LibLogRel/LogRelEmpty.v`, which this file re-exports, and they are named here by abbreviations |
| `MLTT/LogicalRelation/Definition/Def.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/Definition/Helper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d`, without the Σ and identity parts |
| `MLTT/LogicalRelation.v` | adapted | LogRel-Coq `theories/LogicalRelation.v` at `9ca549d`, without `Sig` and `Id` |
| `MLTT/LogicalRelation/Examples.v` | written | The logical relation of LogRel-Coq, as adapted here |
| `MLTT/LogicalRelation/Induction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Induction.v` at `9ca549d`, embedding and induction principles, without the Σ and identity cases |
| `MLTT/LogicalRelation/Inversion.v` | adapted | The same file, its inversion principles, without the Σ and identity cases |
| `MLTT/LogicalRelation/Escape.v` | adapted | LogRel-Coq `theories/LogicalRelation/Escape.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/Irrelevance.v` | adapted | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/Symmetry.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/TransitivityLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, its section `TransitivityLemmas`, without the Σ and identity cases |
| `MLTT/LogicalRelation/Transitivity.v` | adapted | The same file, from there to `transLR`, without the Σ and identity cases |
| `MLTT/LogicalRelation/TransitivityConsequences.v` | ported | The same file, from `perLRTy` to the end |
| `MLTT/LogicalRelation/Weakening.v` | adapted | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/Neutral.v` | adapted | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/InstKripke.v` | ported | LogRel-Coq `theories/LogicalRelation/InstKripke.v` at `9ca549d` |
| `MLTT/LogicalRelation/Reduction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`, without the Σ and identity cases; since 2026-10-20 `red_redtywf_trans` and `red_redtmwf_trans` are abbreviations of `LibLogRel/LogRelReductionLemmas.v`'s |
| `MLTT/LogicalRelation/NormalRed.v` | adapted | LogRel-Coq `theories/LogicalRelation/NormalRed.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/Properties.v` | adapted | LogRel-Coq `theories/LogicalRelation/Properties.v` at `9ca549d`, listing the split files |
| `MLTT/LogicalRelation/Introductions/Universe.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Universe.v` at `9ca549d` |
| `MLTT/LogicalRelation/Introductions/Poly.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Poly.v` at `9ca549d` |
| `MLTT/LogicalRelation/Introductions/Pi.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Pi.v` at `9ca549d` |
| `MLTT/LogicalRelation/Introductions/Application.v` | adapted | LogRel-Coq `theories/LogicalRelation/Introductions/Application.v` at `9ca549d`, its Smpl hook replaced by a redefinition of the refolding step |
| `MLTT/LogicalRelation/Introductions/SimpleArr.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/SimpleArr.v` at `9ca549d` |
| `MLTT/LogicalRelation/Introductions/Nat.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Nat.v` at `9ca549d` |
| `MLTT/LogicalRelation/Introductions/Empty.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Empty.v` at `9ca549d` |
| `MLTT/Validity/Validity.v` | adapted | LogRel-Coq `theories/Validity/Validity.v` at `9ca549d`, up to its section `Inductions` |
| `MLTT/Validity/Induction.v` | adapted | The same file, from its section `Inductions` to the end |
| `MLTT/Validity/Irrelevance.v` | adapted | LogRel-Coq `theories/Validity/Irrelevance.v` at `9ca549d`, up to `transValid` |
| `MLTT/Validity/IrrelevancePER.v` | adapted | The same file, from `perValid` to the end |
| `MLTT/Validity/Properties.v` | adapted | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d`, up to `embValidTyOne` |
| `MLTT/Validity/Escape.v` | adapted | The same file, from `soundCtxId` to the end |
| `MLTT/Validity/ValidityTactics.v` | adapted | LogRel-Coq `theories/Validity/ValidityTactics.v` at `9ca549d`, up to its module `Examples` |
| `MLTT/Validity/ValidityTacticsMore.v` | ported | The same file, from its module `Examples` to the end; since 2026-10-20 its module `HoistLetIn` is `LibLogRel/HoistLetIn.v` |
| `MLTT/Validity/Introductions/Universe.v` | ported | LogRel-Coq `theories/Validity/Introductions/Universe.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Var.v` | ported | LogRel-Coq `theories/Validity/Introductions/Var.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Poly.v` | ported | LogRel-Coq `theories/Validity/Introductions/Poly.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Pi.v` | ported | LogRel-Coq `theories/Validity/Introductions/Pi.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Application.v` | ported | LogRel-Coq `theories/Validity/Introductions/Application.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Lambda.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, up to `betaValid` |
| `MLTT/Validity/Introductions/Eta.v` | adapted | The same file, from `redtm_app_helper` to the end, with the section's context restated |
| `MLTT/Validity/Introductions/SimpleArr.v` | ported | LogRel-Coq `theories/Validity/Introductions/SimpleArr.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Nat.v` | ported | LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Empty.v` | ported | LogRel-Coq `theories/Validity/Introductions/Empty.v` at `9ca549d` |
| `MLTT/Fundamental/Definitions.v` | ported | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, its records `FundCon` to `FundSubstConv` |
| `MLTT/Fundamental/Cases.v` | adapted | The same file, the cases from `FundConNil` to `FundTmEqFunEta`; `FundTmEqAppCong` builds its record before the term case, since `opector` leaves the goals in another order here |
| `MLTT/Fundamental/CasesConv.v` | adapted | The same file, the cases from `FundTmEqRefl` to `FundTmEqEmptyElimCong`, without Σ and identity types; the congruences of the eliminators prove the type of the conversion by `substS` |
| `MLTT/Fundamental/Fundamental.v` | adapted | The same file, from `Fundamental` to the end, without the Σ and identity cases |
| `MLTT/TypingProperties/NormalisationDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d`, the record `normalising`; deep normalisation is in `DeepNormDefinition.v`; the record `normalising` is in `LibLogRel/NormalisationDefinition.v` since 2026-10-19 and named here by an abbreviation |
| `MLTT/TypingProperties/DeepNormDefinition.v` | adapted | The same file, deep normalisation up to its induction principle, without the Σ and identity cases; the example `dnorm_succ_zero` written here |
| `MLTT/TypingProperties/DeepNormProperties.v` | adapted | The same file, its lemmas `dnf_whnf`, `dnf_ren` and `dnf_det`, without the Σ and identity cases |
| `MLTT/TypingProperties/PropertiesDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/PropertiesDefinition.v` at `9ca549d`, the classes `TypingSubst`, `TypeReductionComplete`, `TypeConstructorsInj`, `ConvNeutralConv`, `NeutralInj`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies`, without the Σ and identity cases; `TypeReductionComplete`, `ConvNeutralConv`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies` are in `LibLogRel/PropertiesDefinition.v` since 2026-10-19 and named here by abbreviations |
| `MLTT/TypingProperties/Substitution.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `Subst` and the instance `TypingSubstLogRel`, exported instead of local |
| `MLTT/TypingProperties/SubstConsequences.v` | adapted | LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d`, its section `MoreSubst`, without `scons2_well_subst` and `typing_subst2` |
| `MLTT/TypingProperties/Stability.v` | ported | The same file, its sections `Stability` and `ElimSuccHyp` |
| `MLTT/TypingProperties/Boundary.v` | adapted | The same file, its section `Boundary` to `conv_ctx_refl_l`, without the Σ and identity cases |
| `MLTT/TypingProperties/ConvCtx.v` | adapted | The same file, its sections `ConvCtx` and `TypingStronger`, without `idElimMotiveCtxConv` |
| `MLTT/TypingProperties/TypeConstructors.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `TypeConstructors` and two instances, exported instead of local, without the Σ and identity cases |
| `MLTT/TypingProperties/TypeInjectivity.v` | adapted | LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`, its first section `TypeConstructors`, without the Σ and identity cases |
| `MLTT/TypingProperties/SubjectReduction.v` | adapted | The same file, its section `SubjectReduction`, without the cases of projections and J; the two closed corollaries are written here |
| `MLTT/TypingProperties/NormalisationInstance.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `Normalisation` up to the instance for the tag `nf`, without the cases of pairs, projections and J; the tag and its instances made global, in a module |
| `MLTT/TypingProperties/Normalisation.v` | adapted | The same file, the section `Normalisation` from `_tm_norm`, and the instance `NormalisationLogRel`, exported instead of local |
| `MLTT/TypingProperties/WhClassification.v` | adapted | LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`, its section `WhClassification`, without the Σ and identity cases |
| `MLTT/TypingProperties/Consistency.v` | adapted | LogRel-Coq `theories/TypingProperties/NormalisationConsequences.v` at `9ca549d`, its section `Consistency`, without the cases of projections and J, and with `subject_reduction_raw` for `boundary` in `wty_norm`; the two closed corollaries are written here |
| `MLTT/TypingProperties/Canonicity.v` | written | The statement of `nat_canonicity` in the same file's section `Canonicity`; the proof is an induction on reducibility at `tNat`, since deep normalisation is not adapted |
| `MLTT/TypingProperties/NeutralConv.v` | adapted | LogRel-Coq `theories/TypingProperties/NeutralConvProperties.v` at `9ca549d`, its section `NeuConvProperties` up to `conv_neu_refl`, without the cases of projections and J |
| `MLTT/TypingProperties/NeutralConvPER.v` | adapted | The same section from `conv_neu_sym`, without the cases of projections and J |
| `MLTT/TypingProperties/DeclarativeInstance.v` | adapted | The same file, its module `DeclarativeTypingProperties`, without the Σ case; the conversion fields that do not mention neutral conversion proved as in `WeakDeclarativeInstance.v` |
| `MLTT/AlgorithmicJudgments.v` | adapted | LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d`, its section `Definitions`, without the Σ and identity rules; untyped conversion is in `UntypedConversion.v` |
| `MLTT/AlgorithmicInstances.v` | adapted | The same file, from its instances to the end, without untyped conversion; its Smpl hooks replaced by one redefinition of the refolding step |
| `MLTT/AlgorithmicExamples.v` | written | The algorithmic rules of LogRel-Coq, as adapted here |
| `MLTT/UntypedConversion.v` | adapted | LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d`, its section on untyped conversion and the scheme `UAlgoConvInduction`, without the Σ and identity rules, and `algo_uconv_wh` from `theories/Algorithmic/UntypedConvSoundness.v`; the examples written here |
| `MLTT/Algorithmic/Bundled.v` | adapted | LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d`, the tags and records of the bundled judgments |
| `MLTT/Algorithmic/BundledInstances.v` | adapted | The same file, its modules `BundledTypingData` and `BundledIntermediateData`; `BundledTypingData` also redefines the refolding step with every fold, in place of the Smpl hooks |
| `MLTT/Algorithmic/ConvInvariants.v` | adapted | The same file, its section `Invariants` up to `neuAppCongAlg_concl`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvInvariantsElim.v` | adapted | The same section from `neuNatElimCong_prem0` to `neuConvRed_concl`, without the cases of projections and J |
| `MLTT/Algorithmic/ConvInvariantsTerm.v` | adapted | The same section from `termConvRed_prem3` to the end, without the Σ and identity cases |
| `MLTT/Algorithmic/BundledConv.v` | adapted | The same file, its section `BundledConv`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvSoundness.v` | adapted | The same file, its section `ConvSoundness` and `bn_conv_sound`; `algo_conv_sound_tm` written here |
| `MLTT/Algorithmic/BundledTyping.v` | adapted | The same file, its section `BundledTyping`, without the Σ and identity cases |
| `MLTT/Algorithmic/TypingSoundness.v` | adapted | The same file, from `BundledTypingInduction` to the end |
| `MLTT/Algorithmic/Soundness.v` | written | The soundness theorems of the same file, with the instances of the logical relation, and examples of the bundled judgments |
| `MLTT/Algorithmic/ConvWeakening.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`, its section `ConvWk`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvProperties.v` | adapted | The same file, its sections `AlgoConvWh`, `AlgoConvDet` and `TermTypeConv` and the two expansion lemmas, without the Σ and identity cases; the sections `AlgoConvNorm` and `CompleteNormalisation` left out, since deep normalisation is not adapted |
| `MLTT/Algorithmic/ConvConv.v` | adapted | The same file, its section `AlgoConvConv` up to `bundled_conv_conv`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvConvAlgo.v` | adapted | The same section, its corollary `algo_conv_conv` |
| `MLTT/Algorithmic/ConvSymmetry.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d`, its section `Symmetry`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvTransitivity.v` | adapted | The same file, its section `Transitivity`, without the Σ and identity cases; the hypotheses that inversion names are named in its patterns, and a local tactic replaces the repeated proof that a type convertible to `U` or `tNat` is it |
| `MLTT/Algorithmic/ConvInstances.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d`, its module `AlgorithmicConvProperties` up to `ConvTermAlgProperties`, without the Σ and identity cases; the module is named `AlgorithmicConvTmProperties` here |
| `MLTT/Algorithmic/ConvNeuInstance.v` | adapted | The same module from `ConvNeuAlgProperties`, without the cases of projections and J; the module exports `AlgorithmicConvTmProperties` |
| `MLTT/Algorithmic/IntermediateConv.v` | adapted | The same file, its module `IntermediateTypingProperties` up to `ConvNeuIntProperties`, without the Σ and identity cases; the module is named `IntermediateConvProperties` here |
| `MLTT/Algorithmic/IntermediateInstance.v` | adapted | The same module from `RedTermIntProperties`, without the Σ and identity cases; the module exports `IntermediateConvProperties` |
| `MLTT/Algorithmic/ConvCompleteness.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `Completeness`; the closed corollaries `bni_conv_complete`, `algo_conv_ty_complete_closed` and `algo_conv_tm_complete_closed` written here |
| `MLTT/Algorithmic/TypingWeakening.v` | adapted | LogRel-Coq `theories/Algorithmic/AlgorithmicTypingProperties.v` at `9ca549d`, its sections `TypingWk` and `AlgoTypingDet`, without the Σ and identity cases |
| `MLTT/Algorithmic/TypingShapes.v` | adapted | The same file, its sections `SmallLarge` and `InferShape`, without `infer_sig` |
| `MLTT/Algorithmic/AlgorithmicTyping.v` | adapted | The same file, its module `AlgorithmicTypingProperties` up to `TypingAlgProperties`, without the Σ and identity cases; the module is named `AlgorithmicTypingTyProperties` here |
| `MLTT/Algorithmic/AlgorithmicInstance.v` | adapted | The same module from `RedTermAlgProperties`, without the Σ and identity cases; the module exports `AlgorithmicTypingTyProperties` |
| `MLTT/Algorithmic/TypingCompleteness.v` | written | The closed completeness theorems, following LogRel-Coq `theories/Decidability.v` at `9ca549d`, which takes the same instances; `type_uniqueness` adapted from the end of `theories/Algorithmic/AlgorithmicTypingProperties.v` |
| `MLTT/Algorithmic/DeepNormalisation.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`, its sections `AlgoConvNorm` and `CompleteNormalisation`; the closed corollaries `dnorm_tm_closed` and `dnorm_ty_closed` written here |
| `MLTT/Checker/DecisionBasics.v` | written | The type of decisions and the tactic refuting mismatched conversions written here; the uniqueness of neutral types restates the use of `dnf_det` and `algo_conv_dnorm` in LogRel-Coq `theories/Checkers/Termination.v` at `9ca549d`, section `ConversionTerminates` |
| `MLTT/Checker/ConvDecision.v` | written | LogRel-Coq `theories/Checkers/Functions.v` at `9ca549d`, its conversion functions, and `theories/Checkers/Termination.v`, its section `ConversionTerminates`; the decision is defined by the induction on deep normalisation that the termination proof uses, without the partial-function monad |
| `MLTT/Checker/ConvDecisionClosed.v` | written | The decisions for well-typed sides, combining the decision with soundness and completeness as LogRel-Coq `theories/Decidability.v` at `9ca549d` does for type checking |
| `MLTT/Checker/TypingDecision.v` | written | LogRel-Coq `theories/Checkers/Functions.v` at `9ca549d`, its typing functions, and `theories/Checkers/Termination.v`, its section `TypingTerminates`; the decision is defined by recursion on the term, without the partial-function monad; `term_eq_dec` and `in_ctx_dec` written here |
| `MLTT/Checker/Decidability.v` | written | LogRel-Coq `theories/Decidability.v` at `9ca549d`, its function `check`, here `typing_dec`; the other decisions written here |
| `MLTT/Algorithmic/UConvInvariants.v` | adapted | LogRel-Coq `theories/Algorithmic/UntypedConvSoundness.v` at `9ca549d`, its section `PremisePreserve`, without the lemmas used only for termination and the Σ and identity cases |
| `MLTT/Algorithmic/UConvSoundness.v` | adapted | The same file, its section `UConvSound`, without the Σ and identity cases; the closed corollaries written here |
| `MLTT/Algorithmic/UConvStrengthening.v` | adapted | LogRel-Coq `theories/Algorithmic/Strengthening.v` at `9ca549d`, its section `UConvStr`, without the Σ and identity cases |
| `MLTT/Algorithmic/UConvCompleteness.v` | adapted | LogRel-Coq `theories/Algorithmic/UntypedTypedConv.v` at `9ca549d`, its section `TypedToUntyped`, without the Σ and identity cases; the closed corollaries written here |
| `MLTT/Algorithmic/UConvInvariantsRed.v` | adapted | LogRel-Coq `theories/Algorithmic/UntypedConvSoundness.v` at `9ca549d`, its lemmas `LamCongUAlg_prem0_red`, `LamNeUAlg_prem0_red` and `NeLamUAlg_prem0_red`, and `theories/Algorithmic/UntypedTypedConv.v`, its section `NeutralConversion` |
| `MLTT/Algorithmic/UConvTyped.v` | adapted | LogRel-Coq `theories/Algorithmic/UntypedTypedConv.v` at `9ca549d`, its section `UntypedToTyped`, without the Σ and identity cases |
| `MLTT/Algorithmic/UConvClosed.v` | written | The closed implications and equivalences, following LogRel-Coq `theories/Algorithmic/UntypedTypedConv.v` at `9ca549d`, which states them under the instances discharged here |
| `MLTT/Algorithmic/UTyping.v` | written | The tag `ual` for algorithmic typing over untyped conversion, its examples and soundness, following LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d`, whose typing is parametric in its conversion |
| `MLTT/Algorithmic/UTypingTyped.v` | written | The translations between typing over untyped and over typed conversion, following the invariant induction of LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` |
| `MLTT/Checker/UTypingDecision.v` | written | Completeness and decision of typing over untyped conversion, carried from the typed ones; LogRel-Coq's separate untyped checker is not adapted |

## MLTTSigmaId

D2, D1 with Σ types (with η) and identity types with judgmental J.
Adapted from LogRel-Coq at the same commit as D1,
`9ca549d553bd41a6c00efb0655d23fa9a8dabd48`, MIT, notice in
`licenses/LogRel-Coq.txt`; the theory there is D2's, so its Σ and
identity rules are kept. The common changes are D1's, except that
nothing is removed: the Smpl plugin is replaced by redefining the
refolding tactic, imports use `Stdlib`, and files over 250 lines are
split. D1's files that do not mention terms (`Utils`, `Tactics`,
`AutoSubst/core`, `AutoSubst/unscoped`, `Syntax/BasicAst`) are imported
from the library `LibLogRel` rather than copied.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTSigmaId/AutoSubst/Ast.v` | adapted | LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` (generated by Autosubst 2): terms, congruence lemmas and renaming |
| `MLTTSigmaId/AutoSubst/AstSubst.v` | adapted | The same file, substitution, its identity law and extensionality of renaming |
| `MLTTSigmaId/AutoSubst/AstExt.v` | adapted | The same file, extensionality of substitution and composition of renamings |
| `MLTTSigmaId/AutoSubst/AstComp.v` | adapted | The same file, composition of renamings with substitutions |
| `MLTTSigmaId/AutoSubst/AstCompSubst.v` | adapted | The same file, composition of substitutions and the composition laws |
| `MLTTSigmaId/AutoSubst/AstLaws.v` | adapted | The same file, renaming as substitution and the identity laws |
| `MLTTSigmaId/AutoSubst/AstNotations.v` | adapted | The same file, instances, notations and `asimpl`; module wrapper removed |
| `MLTTSigmaId/AutoSubst/Extra.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d`; the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19 |
| `MLTTSigmaId/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTTSigmaId/Notations.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d`, the judgment notations; logical relation and validity notations left out; the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class` |
| `MLTTSigmaId/Syntax/NormalForms.v` | adapted | LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d`, normal and neutral forms and their restricted classes |
| `MLTTSigmaId/Syntax/NormalFormsCanonical.v` | adapted | The same file, canonical forms and stacks |
| `MLTTSigmaId/Syntax/NormalFormsRen.v` | adapted | The same file, its renaming lemmas |
| `MLTTSigmaId/Syntax/Weakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d`: the renaming laws of the terms, `wk1` named for them, `fold_wk_ren` to `wk_up_ren`; the weakenings are in `LibLogRel/Syntax/WellWeakening.v` since 2026-10-19 |
| `MLTTSigmaId/Syntax/WeakeningSimpl.v` | adapted | The same file, normal forms under weakening and `bsimpl` |
| `MLTTSigmaId/Syntax/WeakeningLemmas.v` | adapted | The same file, rewriting equations that mention term constructors (context access and the rest in `LibLogRel/Syntax/WellWeakeningLemmas.v`, and the equations on weakenings and substitution in `LibLogRel/Syntax/WeakeningSubstLemmas.v`, since 2026-10-19) |
| `MLTTSigmaId/Syntax/UntypedReduction.v` | adapted | LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d`, reduction and determinism |
| `MLTTSigmaId/Syntax/UntypedReductionLemmas.v` | adapted | The same file, stability under renaming and congruence lemmas |
| `MLTTSigmaId/Syntax/All.v` | adapted | LogRel-Coq `theories/Syntax/All.v` at `9ca549d`, listing the split files |
| `MLTTSigmaId/DeclarativeTyping.v` | adapted | LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d`, the five mutual judgments, laid out with several premises to a line to fit the size limit |
| `MLTTSigmaId/DeclarativeInstances.v` | adapted | The same file, typed reduction, neutral conversion and the instances |
| `MLTTSigmaId/DeclarativeInduction.v` | adapted | The same file, the induction principle and generation |
| `MLTTSigmaId/Examples.v` | written | The declarative rules of LogRel-Coq, as adapted here |
| `MLTTSigmaId/GenericTyping.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`, the generic definitions, with `isWfPair`; since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions and pairs in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v` |
| `MLTTSigmaId/GenericTypingProperties.v` | adapted | The same file, the property classes for contexts, types, typing and conversion; since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v`, and the fields of `WfTypeProperties`, `TypingProperties`, `ConvTypeProperties` and `ConvTermProperties` that mention no term constructor but the universe are the classes `WfTypeBaseProperties` and `TypingBaseProperties` in `LibLogRel/TypingBaseProperties.v`, `ConvTypeBaseProperties` in `LibLogRel/ConvTypeBaseProperties.v` and `ConvTermBaseProperties` in `LibLogRel/ConvTermBaseProperties.v`, named here for the terms; since 2026-10-19 `WfTypeProperties` and `ConvTypeProperties` are in `LibLogRel/SigIdTypeProperties.v` and `ConvTermProperties` in `LibLogRel/SigIdConvTermProperties.v`, and this file names them for its terms; since 2026-10-19 `TypingProperties` is in `LibLogRel/SigIdTypingProperties.v`, named here for the terms |
| `MLTTSigmaId/GenericTypingBundle.v` | adapted | The same file, the classes for neutral conversion and reduction, the bundle and its hints; since 2026-10-19 `RedTypeProperties` is in `LibLogRel/RedTypeProperties.v`, and the fields of `ConvNeuProperties` and `RedTermProperties` that mention no term constructor are the classes `ConvNeuBaseProperties` and `RedTermBaseProperties` in `LibLogRel/ConvNeuBaseProperties.v` and `LibLogRel/RedTermBaseProperties.v`, all named here for the terms; since 2026-10-19 the fields of `ConvNeuProperties` but J's are in `LibLogRel/SigIdConvNeuProperties.v`, named here for the terms, and the neutral conversion of J is the class `ConvNeuIdElimProperties`; since 2026-10-19 the fields of `RedTermProperties` but J's reductions are in `LibLogRel/SigIdRedTermProperties.v`, named here for the terms, and J's reductions are the class `RedTermIdElimProperties` |
| `MLTTSigmaId/GenericTypingRenToWk.v` | adapted | The same file, the `renToWk` tactic; since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v`, applied here to the terms' `ren_term` and `upRen_term_term` |
| `MLTTSigmaId/GenericConsequences.v` | adapted | The same file, meta-conversion and well-typed reduction; since 2026-10-19 `well_typed_well_formed` and `well_formed_well_typed` are in `LibLogRel/GenericJudgments.v`; the meta-conversion lemmas are in `LibLogRel/GenericProperties.v`; the lemmas on well-formed reduction that need only `RedTypeProperties` or `RedTermBaseProperties` are in `LibLogRel/RedTypeProperties.v` and `LibLogRel/RedTermBaseProperties.v`; the other lemmas on well-typed reduction but `redtmwf_appwk` are in `LibLogRel/SigIdGenericConsequences.v` |
| `MLTTSigmaId/GenericDerived.v` | adapted | The same file, derived rules for arrows, identity and composition; the section's local hints restated; since 2026-10-19 `ty_var0`, `wft_simple_arr`, `convty_simple_arr`, `ty_simple_app`, `convneu_simple_app`, `ty_id`, `ty_id'` and `wft_wk1` are in `LibLogRel/SigIdGenericDerived.v` |
| `MLTTSigmaId/GenericDerivedComp.v` | adapted | The same file, conversion of compositions, η and congruence of abstraction |
| `MLTTSigmaId/GenericDeterminism.v` | adapted | The same file, determinism of typed reduction, with `isWfPair_isPair`; since 2026-10-19 the lemmas `redtm_whnf` to `whredtm_whnf` but `redtmwf_det` are in `LibLogRel/GenericDeterminism.v`, and the instance `WhRedLaws_term` is written here |
| `MLTTSigmaId/GenericAll.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: re-exports the files that one is split into |
| `MLTTSigmaId/TypingProperties/WeakeningCases.v` | adapted | LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d`, the cases of `typing_wk` for the terms and term conversions of Σ and identity types, stated as lemmas over global predicates; the context of J's motive factored into one lemma |
| `MLTTSigmaId/TypingProperties/DeclarativeProperties.v` | adapted | The same file, stability under weakening, the cases in `WeakeningCases.v` applied by name |
| `MLTTSigmaId/TypingProperties/DeclarativeBoundaries.v` | ported | The same file, boundaries and typed reduction |
| `MLTTSigmaId/TypingProperties/WeakDeclarativeInstance.v` | adapted | The same file, the weak declarative instance of the generic interface |
| `MLTTSigmaId/TypingProperties/Examples.v` | written | The generic interface of LogRel-Coq, as adapted here |
| `MLTTSigmaId/LogicalRelation/Definition/Prelude.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Prelude.v` at `9ca549d`, without the hint database `logrel`, `LRPack`, `LRPackAdequate`, `LRAdequate`, `WhRedTyRel`, `WhRedTm` and `WhRedTmRel`, which are in `LibLogRel/LogRelPrelude.v` since 2026-10-19; the classes are named here by abbreviations; it re-exports `LibLogRel/LogRelWhRedTy.v` and `LibLogRel/LogRelWhRedTm.v` and gives this system's instance of `WhTypeLaws` |
| `MLTTSigmaId/LogicalRelation/Definition/Universe.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` at `9ca549d`; since 2026-10-19 the levels, the records `URedTy`, `URedTm` and `URedTmEq`, and `URedTy.wfCtx` are in `LibLogRel/LogRelUniverse.v`, and the records are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v` |
| `MLTTSigmaId/LogicalRelation/Definition/Ne.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Ne.v` at `9ca549d`; since 2026-10-19 the records `neRedTy`, `neRedTmEq` and `NeNf.RedTmEq` and the lemma `NeNf.conv_` are in `LibLogRel/LogRelNe.v`, and `neRedTy` is named here by an abbreviation; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v` |
| `MLTTSigmaId/LogicalRelation/Definition/Poly.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Poly.v` at `9ca549d`; since 2026-10-19 its packs are in `LibLogRel/LogRelPoly.v`, which this file re-exports |
| `MLTTSigmaId/LogicalRelation/Definition/Pi.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Pi.v` at `9ca549d`; since 2026-10-19 its definitions are in `LibLogRel/LogRelPi.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId/LogicalRelation/Definition/Sig.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Sig.v` at `9ca549d`; since 2026-10-19 its definitions are in `LibLogRel/LogRelSig.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId/LogicalRelation/Definition/Nat.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Nat.v` at `9ca549d`; since 2026-10-19 its record `NatRedTy`, the inductive `NatRedTmEq` and `NatPropEq` and their schemes are in `LibLogRel/LogRelNat.v`, which this file re-exports, and they are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`; since 2026-10-19 the access to weak-head normal forms of its terms, with `NatRedTmEqWhRed`, is in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId/LogicalRelation/Definition/Empty.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Empty.v` at `9ca549d`; since 2026-10-19 its records are in `LibLogRel/LogRelEmpty.v`, which this file re-exports, and they are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v` |
| `MLTTSigmaId/LogicalRelation/Definition/Id.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Id.v` at `9ca549d`; since 2026-10-19 its records and `IdPropEq` are in `LibLogRel/LogRelId.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId/LogicalRelation/Definition/Def.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d`; since 2026-10-19 its definitions are in `LibLogRel/LogRelDef.v`, which this file re-exports; the term formers they take are the instances given in the system's `GenericTyping.v`; since 2026-10-19 the folding lemmas are in `LibLogRel/LogRelFold.v`, also re-exported, and `redTyRecFwd`, a headline theorem, is restated here |
| `MLTTSigmaId/LogicalRelation/Definition/Helper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d`, the rebundling of polynomials and Π types and the instances for Π types and the universe; since 2026-10-19 the records `PolyRed` and `ParamRedTy`, `PiRedTy`, `SigRedTy`, `LRPi'` and `LRSig'` are in `LibLogRel/LogRelHelper.v`, which this file re-exports; since 2026-10-19 the instance `URedTmEqWhRedRel` is in `LibLogRel/LogRelWhRedTm.v`; since 2026-10-19 the access to weak-head normal forms of `PiRedTy` and its instance of `WhRedTyRel` are in `LibLogRel/LogRelWhRedTyHelper.v`, which this file re-exports; since 2026-10-19 `PiRedTmWhRed` and `PiRedTmWhRedRel` are in `LibLogRel/LogRelWhRedTmHelper.v`, which this file re-exports and whose class `WhTermLaws` it instantiates; since 2026-10-19 it instantiates the class `TermFormerLaws` of `LibLogRel/TermFormerLaws.v`, which transitivity uses |
| `MLTTSigmaId/LogicalRelation/Definition/HelperSigId.v` | adapted | The same file, the rebundling of Σ and identity types and their instances; since 2026-10-19 the record `IdRedTy`, with `IdRedTmEq`, `IdPropEq` and `LRId'`, is in `LibLogRel/LogRelHelperId.v`, which this file re-exports; since 2026-10-19 the access to weak-head normal forms of `SigRedTy` and `IdRedTy` and their instances of `WhRedTyRel` are in `LibLogRel/LogRelWhRedTyHelper.v`; since 2026-10-19 `SigRedTmWhRed`, `SigRedTmWhRedRel` and `IdRedTmWhRedRel` are in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId/LogicalRelation.v` | adapted | LogRel-Coq `theories/LogicalRelation.v` at `9ca549d`, with `HelperSigId` |
| `MLTTSigmaId/LogicalRelation/Examples.v` | written | The logical relation of LogRel-Coq, as adapted here |
| `MLTTSigmaId/LogicalRelation/Induction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Induction.v` at `9ca549d`, embedding and induction principles; since 2026-10-19 they are in `LibLogRel/LogRelInduction.v`, which this file re-exports |
| `MLTTSigmaId/LogicalRelation/Inversion.v` | adapted | LogRel-Coq `theories/LogicalRelation/Induction.v` at `9ca549d`, its inversion principles; since 2026-10-19 `whredTyLR`, `whredTmLR` and `whredL_conv` are in `LibLogRel/LogRelEscape.v`, and the inversion by the head of a weak-head normal type in `LibLogRel/LogRelInversion.v`, which this file re-exports with an instance of `TypeHeadLaws` |
| `MLTTSigmaId/LogicalRelation/Escape.v` | adapted | LogRel-Coq `theories/LogicalRelation/Escape.v` at `9ca549d`; since 2026-10-19 its lemmas and the tactic `escape` are in `LibLogRel/LogRelEscape.v`, which this file re-exports, and `escapeTm`, a headline theorem, is restated here |
| `MLTTSigmaId/LogicalRelation/IrrelevanceSigId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d`, sections `IrrΣ` and `IrrId`, as lemmas over an unfolded `irr`; since 2026-10-19 the lemmas are in `LibLogRel/LogRelIrrelevanceSigId.v`, which this file re-exports, and `irrΣ` and `irrId`, headline theorems, are restated here |
| `MLTTSigmaId/LogicalRelation/Irrelevance.v` | adapted | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d`, the rest of the file, applying the Σ and identity cases by `refine`; since 2026-10-19 the lemmas are in `LibLogRel/LogRelIrrelevance.v`, which this file re-exports, and `irrLR` and `cumLR`, headline theorems, are restated here |
| `MLTTSigmaId/LogicalRelation/SymmetryLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, section `SymLemmas`; since 2026-10-19 the lemmas are in `LibLogRel/LogRelSymmetry.v` (since 2026-10-20 `LogRelSymmetryLemmas.v` and `LogRelSymmetrySigId.v`), which this file re-exports, and `symLRΣ` and `symLRId`, headline theorems, are restated here |
| `MLTTSigmaId/LogicalRelation/Symmetry.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, from `symLR_rec` to the end; since 2026-10-19 the lemmas are in `LibLogRel/LogRelSymmetry.v`, which this file re-exports since 2026-10-20, and `symLR`, a headline theorem, is restated here |
| `MLTTSigmaId/LogicalRelation/TransitivityLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, section `TransitivityLemmas` without `transΣ` and `transId`; since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityLemmas.v`, which this file re-exports |
| `MLTTSigmaId/LogicalRelation/TransitivityLemmasSigId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, sections `transΣ` and `transId`; since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityLemmasSigId.v`, which this file re-exports, and `transLRΣ` and `transLRId`, headline theorems, are restated here |
| `MLTTSigmaId/LogicalRelation/Transitivity.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, from the end of `TransitivityLemmas` to `transLR`; since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivity.v`, which this file re-exports, and `transLR`, a headline theorem, is restated here |
| `MLTTSigmaId/LogicalRelation/TransitivityConsequences.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, from `perLRTy` to the end; since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityConsequences.v`, which this file re-exports, with the instance `TypeHeadLaws_term` they need; the instances and `perLRTm`, a headline theorem, are restated here |
| `MLTTSigmaId/LogicalRelation/WeakeningLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d`, up to `wkNeNfEq` |
| `MLTTSigmaId/LogicalRelation/Weakening.v` | adapted | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d`, from `wkLR_rec` to the end |
| `MLTTSigmaId/LogicalRelation/NeutralLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d`, to the end of section `ReflectSig` |
| `MLTTSigmaId/LogicalRelation/Neutral.v` | adapted | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d`, from `reflect_Nat` to the end |
| `MLTTSigmaId/LogicalRelation/InstKripke.v` | ported | LogRel-Coq `theories/LogicalRelation/InstKripke.v` at `9ca549d` |
| `MLTTSigmaId/LogicalRelation/ReductionLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`, up to `redwfSubstTmEq`; since 2026-10-19 the lemmas are in `LibLogRel/LogRelReductionLemmas.v`, which this file re-exports, and `redSubstTmEq` is restated from it |
| `MLTTSigmaId/LogicalRelation/Reduction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`, from `redFwd` to the end; since 2026-10-19 the lemmas are in `LibLogRel/LogRelReduction.v`, which this file re-exports, and `redTmFwd'` is restated from it |
| `MLTTSigmaId/LogicalRelation/NormalRed.v` | adapted | LogRel-Coq `theories/LogicalRelation/NormalRed.v` at `9ca549d`, importing `TransitivityConsequences` for the PER instance it uses |
| `MLTTSigmaId/LogicalRelation/Properties.v` | adapted | LogRel-Coq `theories/LogicalRelation/Properties.v` at `9ca549d`, listing the split files |
| `MLTTSigmaId/LogicalRelation/Introductions/Universe.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Universe.v` at `9ca549d` |
| `MLTTSigmaId/LogicalRelation/Introductions/Poly.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Poly.v` at `9ca549d` |
| `MLTTSigmaId/LogicalRelation/Introductions/Pi.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Pi.v` at `9ca549d` |
| `MLTTSigmaId/LogicalRelation/Introductions/Application.v` | adapted | LogRel-Coq `theories/LogicalRelation/Introductions/Application.v` at `9ca549d`, its Smpl hook replaced by a redefinition of the refolding step |
| `MLTTSigmaId/LogicalRelation/Introductions/SimpleArr.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/SimpleArr.v` at `9ca549d` |
| `MLTTSigmaId/LogicalRelation/Introductions/Nat.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Nat.v` at `9ca549d` |
| `MLTTSigmaId/LogicalRelation/Introductions/Empty.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Empty.v` at `9ca549d` |
| `MLTTSigmaId/LogicalRelation/Introductions/Sigma.v` | adapted | LogRel-Coq `theories/LogicalRelation/Introductions/Sigma.v` at `9ca549d`, up to `sndRed` |
| `MLTTSigmaId/LogicalRelation/Introductions/SigmaPair.v` | adapted | LogRel-Coq `theories/LogicalRelation/Introductions/Sigma.v` at `9ca549d`, from `pairFstRed` to the end, in a section that imports `SigRedTmEq` |
| `MLTTSigmaId/LogicalRelation/Introductions/Id.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Id.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Validity.v` | adapted | LogRel-Coq `theories/Validity/Validity.v` at `9ca549d`, up to its section `Inductions` |
| `MLTTSigmaId/Validity/Induction.v` | adapted | LogRel-Coq `theories/Validity/Validity.v` at `9ca549d`, from its section `Inductions` to the end |
| `MLTTSigmaId/Validity/Irrelevance.v` | adapted | LogRel-Coq `theories/Validity/Irrelevance.v` at `9ca549d`, up to `transValid` |
| `MLTTSigmaId/Validity/IrrelevancePER.v` | adapted | LogRel-Coq `theories/Validity/Irrelevance.v` at `9ca549d`, from `perValid` to the end |
| `MLTTSigmaId/Validity/Properties.v` | adapted | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d`, up to `embValidTyOne` |
| `MLTTSigmaId/Validity/Escape.v` | adapted | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d`, from `soundCtxId` to the end |
| `MLTTSigmaId/Validity/ValidityTactics.v` | adapted | LogRel-Coq `theories/Validity/ValidityTactics.v` at `9ca549d`, up to its module `Examples` |
| `MLTTSigmaId/Validity/ValidityTacticsMore.v` | ported | LogRel-Coq `theories/Validity/ValidityTactics.v` at `9ca549d`, from its module `Examples` to the end; since 2026-10-20 its module `HoistLetIn` is `LibLogRel/HoistLetIn.v` |
| `MLTTSigmaId/Validity/Introductions/Universe.v` | ported | LogRel-Coq `theories/Validity/Introductions/Universe.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Introductions/Var.v` | ported | LogRel-Coq `theories/Validity/Introductions/Var.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Introductions/Poly.v` | ported | LogRel-Coq `theories/Validity/Introductions/Poly.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Introductions/Pi.v` | ported | LogRel-Coq `theories/Validity/Introductions/Pi.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Introductions/Application.v` | ported | LogRel-Coq `theories/Validity/Introductions/Application.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Introductions/Lambda.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, up to `betaValid` |
| `MLTTSigmaId/Validity/Introductions/Eta.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, from `redtm_app_helper` to the end, with the section's context restated |
| `MLTTSigmaId/Validity/Introductions/SimpleArr.v` | ported | LogRel-Coq `theories/Validity/Introductions/SimpleArr.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Introductions/Nat.v` | ported | LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Introductions/Empty.v` | ported | LogRel-Coq `theories/Validity/Introductions/Empty.v` at `9ca549d` |
| `MLTTSigmaId/Validity/Introductions/Sigma.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Sigma.v` at `9ca549d`, up to section `ProjRed` |
| `MLTTSigmaId/Validity/Introductions/SigmaPair.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Sigma.v` at `9ca549d`, its section `PairRed` |
| `MLTTSigmaId/Validity/Introductions/Id.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Id.v` at `9ca549d`, up to `idElimMotiveScons2Red` |
| `MLTTSigmaId/Validity/Introductions/IdElim.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Id.v` at `9ca549d`, from `IdElimValid` to the end, with the section's context restated |
| `MLTTSigmaId/Fundamental/Definitions.v` | ported | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, its records `FundCon` to `FundSubstConv` |
| `MLTTSigmaId/Fundamental/Cases.v` | adapted | The same file, the cases from `FundConNil` to `FundTmEqFunEta`, as in `MLTT/Fundamental/Cases.v` |
| `MLTTSigmaId/Fundamental/CasesConv.v` | adapted | The same file, the cases from `FundTmEqRefl` to `FundTmEqEmptyElimCong`, as in `MLTT/Fundamental/CasesConv.v` |
| `MLTTSigmaId/Fundamental/CasesSig.v` | ported | The same file, the cases from `FundTySig` to `FundTmEqSndBeta` |
| `MLTTSigmaId/Fundamental/CasesId.v` | ported | The same file, the cases from `FundTyId` to `FundTmEqIdElimRefl` |
| `MLTTSigmaId/Fundamental/Fundamental.v` | ported | The same file, from `Fundamental` to the end |
| `MLTTSigmaId/TypingProperties/NormalisationDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d`, the record `normalising`; deep normalisation is in `DeepNormDefinition.v`; the record `normalising` is in `LibLogRel/NormalisationDefinition.v` since 2026-10-19 and named here by an abbreviation |
| `MLTTSigmaId/TypingProperties/DeepNormDefinition.v` | adapted | The same file, deep normalisation up to its induction principle; the example `dnorm_succ_zero` written here |
| `MLTTSigmaId/TypingProperties/DeepNormProperties.v` | adapted | The same file, its lemmas `dnf_whnf`, `dnf_ren` and `dnf_det` |
| `MLTTSigmaId/TypingProperties/PropertiesDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/PropertiesDefinition.v` at `9ca549d`, the classes `TypingSubst`, `TypeReductionComplete`, `TypeConstructorsInj`, `ConvNeutralConv`, `NeutralInj`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies`; `TypeReductionComplete`, `ConvNeutralConv`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies` are in `LibLogRel/PropertiesDefinition.v` since 2026-10-19 and named here by abbreviations |
| `MLTTSigmaId/TypingProperties/Substitution.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `Subst` and the instance `TypingSubstLogRel`, exported instead of local |
| `MLTTSigmaId/TypingProperties/SubstConsequences.v` | ported | LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d`, its section `MoreSubst` |
| `MLTTSigmaId/TypingProperties/Stability.v` | ported | The same file, its sections `Stability` and `ElimSuccHyp` |
| `MLTTSigmaId/TypingProperties/Boundary.v` | ported | The same file, from `idElimMotiveCtx` to `conv_ctx_refl_l`; over 250 lines, kept whole as one subject |
| `MLTTSigmaId/TypingProperties/ConvCtx.v` | ported | The same file, its sections `ConvCtx` and `TypingStronger` |
| `MLTTSigmaId/TypingProperties/TypeConstructors.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `TypeConstructors` and two instances, exported instead of local |
| `MLTTSigmaId/TypingProperties/TypeInjectivity.v` | ported | LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`, its first section `TypeConstructors`; over 250 lines, kept whole as one subject |
| `MLTTSigmaId/TypingProperties/SubjectReduction.v` | adapted | The same file, its section `SubjectReduction`; the two closed corollaries are written here, as in `MLTT/TypingProperties/SubjectReduction.v` |
| `MLTTSigmaId/TypingProperties/NormalisationInstance.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `Normalisation` up to the instance for the tag `nf`; the tag and its instances made global, in a module |
| `MLTTSigmaId/TypingProperties/Normalisation.v` | adapted | The same file, the section `Normalisation` from `_tm_norm`, and the instance `NormalisationLogRel`, exported instead of local |
| `MLTTSigmaId/TypingProperties/WhClassification.v` | adapted | LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`, its section `WhClassification` and the lemma `idElimConv` after it |
| `MLTTSigmaId/TypingProperties/Consistency.v` | adapted | LogRel-Coq `theories/TypingProperties/NormalisationConsequences.v` at `9ca549d`, its section `Consistency`, with `subject_reduction_raw` for `boundary` in `wty_norm`; the two closed corollaries are written here, as in `MLTT/TypingProperties/Consistency.v` |
| `MLTTSigmaId/TypingProperties/Canonicity.v` | written | The statement of `nat_canonicity` in the same file's section `Canonicity`; the proof is `MLTT/TypingProperties/Canonicity.v`'s induction on reducibility at `tNat`, since deep normalisation is not adapted |
| `MLTTSigmaId/TypingProperties/NeutralConv.v` | ported | LogRel-Coq `theories/TypingProperties/NeutralConvProperties.v` at `9ca549d`, its section `NeuConvProperties` up to `conv_neu_refl` |
| `MLTTSigmaId/TypingProperties/NeutralConvPER.v` | ported | The same section from `conv_neu_sym` |
| `MLTTSigmaId/TypingProperties/DeclarativeInstance.v` | adapted | The same file, its module `DeclarativeTypingProperties`; the conversion fields that do not mention neutral conversion proved as in `WeakDeclarativeInstance.v` |
| `MLTTSigmaId/AlgorithmicJudgments.v` | ported | LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d`, its section `Definitions`; untyped conversion left out, as in D1 |
| `MLTTSigmaId/AlgorithmicInstances.v` | adapted | The same file, from its instances to the end, without untyped conversion; its Smpl hooks replaced by one redefinition of the refolding step |
| `MLTTSigmaId/AlgorithmicExamples.v` | written | The algorithmic rules of LogRel-Coq, as adapted here |
| `MLTTSigmaId/Algorithmic/Bundled.v` | adapted | LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d`, the tags and records of the bundled judgments |
| `MLTTSigmaId/Algorithmic/BundledInstances.v` | adapted | The same file, its modules `BundledTypingData` and `BundledIntermediateData`; `BundledTypingData` also redefines the refolding step with every fold, in place of the Smpl hooks |
| `MLTTSigmaId/Algorithmic/ConvInvariants.v` | adapted | The same file, its section `Invariants` up to `neuAppCongAlg_concl`, with the Σ and identity cases |
| `MLTTSigmaId/Algorithmic/ConvInvariantsElim.v` | adapted | The same section from `neuNatElimCong_prem0` to `neuConvRed_concl`, those of projections and J in `ConvInvariantsSigId.v` |
| `MLTTSigmaId/Algorithmic/ConvInvariantsTerm.v` | adapted | The same section from `termConvRed_prem3` to the end, those of Σ and identity types in `ConvInvariantsSigId.v` |
| `MLTTSigmaId/Algorithmic/ConvInvariantsSigId.v` | ported | The same section, from `neuFstCongAlg_prem0` to `neuIdElimCong_concl` and from `termSigCongAlg_prem0` to `termIdReflCong_concl` |
| `MLTTSigmaId/Algorithmic/BundledConv.v` | adapted | The same file, its section `BundledConv` |
| `MLTTSigmaId/Algorithmic/ConvSoundness.v` | adapted | The same file, its section `ConvSoundness` and `bn_conv_sound`; `algo_conv_sound_tm` written here |
| `MLTTSigmaId/Algorithmic/BundledTyping.v` | adapted | The same file, its section `BundledTyping` |
| `MLTTSigmaId/Algorithmic/TypingSoundness.v` | adapted | The same file, from `BundledTypingInduction` to the end |
| `MLTTSigmaId/Algorithmic/Soundness.v` | written | The soundness theorems of the same file, with the instances of the logical relation, and examples of the bundled judgments, among them a pair |
| `MLTTSigmaId/Algorithmic/ConvWeakening.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`, its section `ConvWk` |
| `MLTTSigmaId/Algorithmic/ConvProperties.v` | adapted | The same file, its sections `AlgoConvWh`, `AlgoConvDet` and `TermTypeConv` and the two expansion lemmas; the sections `AlgoConvNorm` and `CompleteNormalisation` are left out, as in D1 |
| `MLTTSigmaId/Algorithmic/ConvConv.v` | adapted | The same file, its section `AlgoConvConv` up to `bundled_conv_conv` |
| `MLTTSigmaId/Algorithmic/ConvConvAlgo.v` | adapted | The same section, its corollary `algo_conv_conv` |
| `MLTTSigmaId/Algorithmic/ConvSymmetry.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d`, its section `Symmetry` |
| `MLTTSigmaId/Algorithmic/ConvTransitivity.v` | adapted | The same file, its section `Transitivity`; as in D1, the hypotheses that inversion names are named in its patterns or found by matching, and a local tactic replaces the repeated proof that a type convertible to `U` or `tNat` is it |
| `MLTTSigmaId/Algorithmic/ConvInstances.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d`, its module `AlgorithmicConvProperties` up to `ConvTermAlgProperties`; the module is named `AlgorithmicConvTmProperties` here, as in D1 |
| `MLTTSigmaId/Algorithmic/ConvNeuInstance.v` | adapted | The same module from `ConvNeuAlgProperties`; the module exports `AlgorithmicConvTmProperties` |
| `MLTTSigmaId/Algorithmic/IntermediateConv.v` | adapted | The same file, its module `IntermediateTypingProperties` up to `ConvNeuIntProperties`; the module is named `IntermediateConvProperties` here, as in D1 |
| `MLTTSigmaId/Algorithmic/IntermediateInstance.v` | adapted | The same module from `RedTermIntProperties`; the module exports `IntermediateConvProperties` |
| `MLTTSigmaId/Algorithmic/ConvCompleteness.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `Completeness`; the closed corollaries `bni_conv_complete`, `algo_conv_ty_complete_closed` and `algo_conv_tm_complete_closed` written here |
| `MLTTSigmaId/Algorithmic/TypingWeakening.v` | adapted | LogRel-Coq `theories/Algorithmic/AlgorithmicTypingProperties.v` at `9ca549d`, its sections `TypingWk` and `AlgoTypingDet` |
| `MLTTSigmaId/Algorithmic/TypingShapes.v` | adapted | The same file, its sections `SmallLarge` and `InferShape` |
| `MLTTSigmaId/Algorithmic/AlgorithmicTyping.v` | adapted | The same file, its module `AlgorithmicTypingProperties` up to `TypingAlgProperties`; the module is named `AlgorithmicTypingTyProperties` here |
| `MLTTSigmaId/Algorithmic/AlgorithmicInstance.v` | adapted | The same module from `RedTermAlgProperties`; the module exports `AlgorithmicTypingTyProperties` |
| `MLTTSigmaId/Algorithmic/TypingCompleteness.v` | written | The closed completeness theorems, following LogRel-Coq `theories/Decidability.v` at `9ca549d`, which takes the same instances; `type_uniqueness` adapted from the end of `theories/Algorithmic/AlgorithmicTypingProperties.v` |
| `MLTTSigmaId/Algorithmic/DeepNormalisation.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`, its sections `AlgoConvNorm` and `CompleteNormalisation`; the closed corollaries `dnorm_tm_closed` and `dnorm_ty_closed` written here |
| `MLTTSigmaId/Checker/DecisionBasics.v` | written | The type of decisions and the tactic refuting mismatched conversions written here; the uniqueness of neutral types restates the use of `dnf_det` and `algo_conv_dnorm` in LogRel-Coq `theories/Checkers/Termination.v` at `9ca549d`, section `ConversionTerminates` |
| `MLTTSigmaId/Checker/ConvDecision.v` | written | LogRel-Coq `theories/Checkers/Functions.v` at `9ca549d`, its conversion functions, and `theories/Checkers/Termination.v`, its section `ConversionTerminates`; the decision is defined by the induction on deep normalisation that the termination proof uses, without the partial-function monad; the cases of Σ and identity types written here as D1's cases |
| `MLTTSigmaId/Checker/ConvDecisionClosed.v` | written | The decisions for well-typed sides, combining the decision with soundness and completeness as LogRel-Coq `theories/Decidability.v` at `9ca549d` does for type checking |
| `MLTTSigmaId/Checker/TypingDecision.v` | written | LogRel-Coq `theories/Checkers/Functions.v` at `9ca549d`, its typing functions, and `theories/Checkers/Termination.v`, its section `TypingTerminates`, with the cases of Σ and identity types; the decision is defined by recursion on the term, without the partial-function monad; `term_eq_dec` and `in_ctx_dec` written here |
| `MLTTSigmaId/Checker/Decidability.v` | written | LogRel-Coq `theories/Decidability.v` at `9ca549d`, its function `check`, here `typing_dec`; the other decisions written here |

## MLTTUniverses

D3, D2 with a countable, cumulative hierarchy of Tarski universes with
lifts. Its Spec is D2's, adapted from LogRel-Coq at
`9ca549d553bd41a6c00efb0655d23fa9a8dabd48`, MIT, notice in
`licenses/LogRel-Coq.txt`, with LogRel-Coq's universe à la Russell
replaced by universes written here: a universe `U l` for every level,
codes for each type former, decoding `tEl` and the lift `cLift`. D1's
files that do not mention terms (`Utils`, `Tactics`, `AutoSubst/core`,
`AutoSubst/unscoped`) are imported from `LibLogRel`; `Syntax/BasicAst` is
not, since D3's universes are indexed by a natural number.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTUniverses/AutoSubst/Ast.v` | adapted | LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` (generated by Autosubst 2): terms, congruence lemmas and renaming; the level of `tSort`, `tEl`, the codes and `cLift` written here in the same form |
| `MLTTUniverses/AutoSubst/AstSubst.v` | adapted | The same file, substitution, its identity law and extensionality of renaming; the cases of the new constructors written here |
| `MLTTUniverses/AutoSubst/AstExt.v` | adapted | The same file, extensionality of substitution and composition of renamings; the cases of the new constructors written here |
| `MLTTUniverses/AutoSubst/AstComp.v` | adapted | The same file, composition of renamings with substitutions; the cases of the new constructors written here |
| `MLTTUniverses/AutoSubst/AstCompSubst.v` | adapted | The same file, composition of substitutions and the composition laws; the cases of the new constructors written here |
| `MLTTUniverses/AutoSubst/AstLaws.v` | adapted | The same file, renaming as substitution and the identity laws; the cases of the new constructors written here |
| `MLTTUniverses/AutoSubst/AstNotations.v` | adapted | The same file, instances, notations and `asimpl`; module wrapper removed |
| `MLTTUniverses/AutoSubst/Extra.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d`; the universe takes a level; the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19 |
| `MLTTUniverses/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTTUniverses/Notations.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d`, the judgment notations; logical relation and validity notations left out; the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class` |
| `MLTTUniverses/Syntax/NormalForms.v` | adapted | LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d`, normal and neutral forms and their restricted classes; `isLift`, the normal forms of codes, decodings and lifts, and `isCode` written here |
| `MLTTUniverses/Syntax/NormalFormsCanonical.v` | adapted | The same file, canonical forms and stacks; the codes and the destructors `eEl` and `eLift` written here |
| `MLTTUniverses/Syntax/NormalFormsRen.v` | adapted | The same file, its renaming lemmas; `isLift_ren` and `isCode_ren` written here |
| `MLTTUniverses/Syntax/Weakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d`: the renaming laws of the terms, `wk1` named for them, `fold_wk_ren` to `wk_up_ren`; the weakenings are in `LibLogRel/Syntax/WellWeakening.v` since 2026-10-19 |
| `MLTTUniverses/Syntax/WeakeningSimpl.v` | adapted | The same file, normal forms under weakening and `bsimpl` |
| `MLTTUniverses/Syntax/WeakeningLemmas.v` | adapted | The same file, rewriting equations that mention term constructors (context access and the rest in `LibLogRel/Syntax/WellWeakeningLemmas.v`, and the equations on weakenings and substitution in `LibLogRel/Syntax/WeakeningSubstLemmas.v`, since 2026-10-19); `wk_cprod` and `wk_csig` written here |
| `MLTTUniverses/Syntax/UntypedReduction.v` | adapted | LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d`, reduction and determinism; the reductions of decoding and lifts written here |
| `MLTTUniverses/Syntax/UntypedReductionLemmas.v` | adapted | The same file, stability under renaming and congruence lemmas; the cases of decoding and lifts written here |
| `MLTTUniverses/Syntax/Lifts.v` | written | Iterated lifts of codes and their renaming and substitution laws, for the universe case of the logical relation |
| `MLTTUniverses/Syntax/All.v` | adapted | LogRel-Coq `theories/Syntax/All.v` at `9ca549d`, listing the split files |
| `MLTTUniverses/DeclarativeTyping.v` | adapted | LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d`, the five mutual judgments; its Russell universe replaced by the universes, codes, decoding and lifts written here |
| `MLTTUniverses/DeclarativeInstances.v` | adapted | The same file, typed reduction, neutral conversion and the instances; the neutral conversion of lifts written here |
| `MLTTUniverses/DeclarativeInduction.v` | adapted | The same file, the induction principle and generation; the generation data of the codes and `el_ty_inv` written here |
| `MLTTUniverses/Examples.v` | written | The declarative rules of LogRel-Coq, as adapted here; since 2026-10-20 the examples of the universes are in `ExamplesUniverses.v` |
| `MLTTUniverses/ExamplesUniverses.v` | written | The rules of the universes, codes, decoding and lifts in `MLTTUniverses/DeclarativeTyping.v` |
| `MLTTUniverses/GenericTyping.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`, the generic definitions, as adapted for D2; since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions and pairs in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v` |
| `MLTTUniverses/GenericTypingProperties.v` | adapted | The same file, the property classes for contexts, types, typing and conversion; the properties of the universes, codes and decodings, which replace the Russell universe's, written here; since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v` |
| `MLTTUniverses/GenericTypingBundle.v` | adapted | The same file, the classes for neutral conversion and reduction, the bundle and its hints; the neutral conversion of lifts and the reductions of decoding and lifts written here |
| `MLTTUniverses/GenericTypingRenToWk.v` | adapted | The same file, the `renToWk` tactic; since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v`, applied here to the terms' `ren_term` and `upRen_term_term` |
| `MLTTUniverses/GenericConsequences.v` | adapted | The same file, meta-conversion and well-typed reduction; `redtywf_el` written here; since 2026-10-19 `well_typed_well_formed` and `well_formed_well_typed` are in `LibLogRel/GenericJudgments.v`; the meta-conversion lemmas are in `LibLogRel/GenericProperties.v` |
| `MLTTUniverses/GenericDerived.v` | adapted | The same file, derived rules for arrows, identity and composition |
| `MLTTUniverses/GenericDerivedComp.v` | adapted | The same file, conversion of compositions, η and congruence of abstraction |
| `MLTTUniverses/GenericDeterminism.v` | adapted | The same file, determinism of typed reduction |
| `MLTTUniverses/GenericAll.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: re-exports the files that one is split into |
| `MLTTUniverses/TypingProperties/WeakeningCases.v` | adapted | LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d`, the cases of `typing_wk` for the terms and term conversions of Σ and identity types, as adapted for D2 |
| `MLTTUniverses/TypingProperties/WeakeningCasesUniv.v` | written | The cases of `typing_wk` for decoding, the codes, the lift and their conversions, in the form of the cases of the same file |
| `MLTTUniverses/TypingProperties/DeclarativeProperties.v` | adapted | LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d`, stability under weakening, the cases in `WeakeningCases.v` and `WeakeningCasesUniv.v` applied by name |
| `MLTTUniverses/TypingProperties/DeclarativeBoundaries.v` | adapted | The same file, boundaries and typed reduction; `redtydecl_el` written here |
| `MLTTUniverses/TypingProperties/WeakDeclarativeInstance.v` | adapted | The same file, the weak declarative instance of the generic interface; the fields of the universes, codes, decoding and lifts written here |
| `MLTTUniverses/TypingProperties/Examples.v` | written | The generic interface of LogRel-Coq, as adapted here, and weakening of codes and decodings |
| `MLTTUniverses/TypingProperties/SubstitutionBasics.v` | adapted | LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d`, its lemmas `subst_wk`, `well_subst_up` and `id_subst`, proved from weakening alone; `well_subst_lift` and `well_subst_single` written here |
| `MLTTUniverses/TypingProperties/Substitution.v` | written | Stability under well-typed substitution by induction on derivations, following `typing_wk` in `DeclarativeProperties.v`; `elimSuccHypTy_subst` adapted from LogRel-Coq `theories/LogicalRelation/Introductions/Nat.v` at `9ca549d` |
| `MLTTUniverses/LogicalRelation/Definition/Prelude.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Prelude.v` at `9ca549d`, its `RedRel`, here valued in `Prop`; McTT `theories/Core/Semantic/PER/Definitions.v` at `2643df3` (MIT), whose `per_univ_elem` takes its term relation up to equivalence (`RelEquiv`) |
| `MLTTUniverses/LogicalRelation/Definition/Universe.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` at `9ca549d`, `URedTy`, `URedTm` and `URedTmEq`, with the level a field, codes as terms and their decodings related at the lower level; McTT's universe case in the same file as above; the lifts of the codes, recorded in `URedTmEq` with `UCodeEq`, written here |
| `MLTTUniverses/LogicalRelation/Definition/Neutral.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Ne.v` at `9ca549d`, `neRedTy` and `neRedTmEq`, with neutral types the decodings of neutral codes that are not lifts, each code neutral at its own universe and the decodings convertible |
| `MLTTUniverses/LogicalRelation/Definition/Pi.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Poly.v` and `Pi.v` at `9ca549d`, `ParamRedTyPack`, `isLRFun` and `PiRedTmEq`, with families of term relations indexed by terms, as McTT's `out_rel`, in place of reducibility packs |
| `MLTTUniverses/LogicalRelation/Definition/Sig.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Sig.v` at `9ca549d`, `isLRPair` and `SigRedTmEq`, over the families of term relations of `Pi.v` |
| `MLTTUniverses/LogicalRelation/Definition/Nat.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Nat.v` at `9ca549d`, `NatRedTy`, `NatRedTmEq` and `NatPropEq`, in `Prop` |
| `MLTTUniverses/LogicalRelation/Definition/Empty.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Empty.v` at `9ca549d`, `EmptyRedTy` and `EmptyRedTmEq`, in `Prop` |
| `MLTTUniverses/LogicalRelation/Definition/Id.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Id.v` at `9ca549d`, `IdRedTyPack`, `IdPropEq` and `IdRedTmEq`, with the carrier's term relation a parameter |
| `MLTTUniverses/LogicalRelation/Definition/Def.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d`, `LR`, `LogRelRec` and `LogRel`, with natural numbers as levels by structural recursion (`LogRelBelow`); McTT's `per_univ_elem_core` and `per_univ_elem` in the file named above, whose cases take their term relations as arguments |
| `MLTTUniverses/LogicalRelation/Examples.v` | written | The test of the experiment "Predicative hierarchy for D3's relation": `U 0` reducible at level 1, its code a reducible term of `U 1` at level 2, and `ℕ → ℕ` reducible at level 0 |
| `MLTTUniverses/LogicalRelation/Escape.v` | written | LogRel-Coq `theories/LogicalRelation/Escape.v` at `9ca549d`, `escape` and `escapeEqTerm`, by cases on the relation, with the judgments under `inhabited` |
| `MLTTUniverses/LogicalRelation/Normalising.v` | written | following `MLTTUniverses/LogicalRelation/Escape.v`, by the same cases on the relation: reducible types and terms reduce to weak-head normal forms, at any instance of the generic interface |
| `MLTTUniverses/LogicalRelation/Cumulativity.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3`, `per_univ_elem_cumu` and `per_univ_elem_cumu_ge`, by induction on the relation |
| `MLTTUniverses/LogicalRelation/Irrelevance.v` | written | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d`, irrelevance of the term relation for one left type; McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3`, `per_univ_elem_right_irrel`, by induction on one derivation and inversion of the other |
| `MLTTUniverses/LogicalRelation/SymmetryCases.v` | written | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, `symParamRedTy`, `symIsLRFun`, `symPiRedTmEq`, `symIsLRPair`, `symSigRedTmEq`, `symNe`, `symNatRedTmEq` and `symIdRedTmEq`, with flipped relations in place of reducibility proofs |
| `MLTTUniverses/LogicalRelation/Symmetry.v` | written | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, `symLR`, the symmetric derivation carrying the flipped term relation; McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3`, `per_univ_elem_sym`, `per_elem_sym` and `per_univ_elem_left_irrel`, with the lower levels by well-founded induction |
| `MLTTUniverses/LogicalRelation/TransitivityCases.v` | written | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, `transLRne`, `transNatRedTmEq`, `transLRU`, `transIdPropEq` and `transIdRedTmEq` |
| `MLTTUniverses/LogicalRelation/TransitivityParam.v` | written | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, `transPolyRed`, `transΠ`, `transLRΠ`, `transΣ` and `transLRΣ`, given the facts about the parts as a record of hypotheses |
| `MLTTUniverses/LogicalRelation/TransitivityParts.v` | written | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, the record `trans` and the `factor` lemma |
| `MLTTUniverses/LogicalRelation/Transitivity.v` | written | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d`, `transLR_rec` and `transLR`, by induction on the first derivation and inversion of the second; McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3`, `per_univ_elem_trans` and `per_elem_trans`, with the lower levels by well-founded induction |
| `MLTTUniverses/LogicalRelation/WeakeningCases.v` | written | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d`, `wkU`, `wkURedTerm`, `wkIdRedTy` and the weakening of neutral types, natural numbers and identity proofs, over term relations in place of reducibility packs |
| `MLTTUniverses/LogicalRelation/WeakeningParam.v` | written | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d`, `wkPoly`, `wkParamRedTy`, `wk_isLRFun`, `wkPiRedTerm`, `wkLRΠ`, `wk_isLRPair` and `wkLRΣ`, over term relations in place of reducibility packs |
| `MLTTUniverses/LogicalRelation/Weakening.v` | written | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d`, `wkLR` and `wkLRTm`, by induction on the derivation with the lower levels by well-founded induction, the weakened term relation given by an existential |
| `MLTTUniverses/LogicalRelation/Reduction.v` | written | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`, `redSubst`, `redURedTm`, `redPiRedTm`, `redSigRedTm`, `redSubstLeftTmEq` and `redSubstTmEq`, by cases on the derivation, keeping its term relation |
| `MLTTUniverses/LogicalRelation/NeutralCases.v` | written | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d`, `neu`, `neU`, `reflect`, `reflect_U`, `reflect_ne`, `reflect_Nat`, `reflect_Empty` and `reflect_Id`, for neutrals that are not lifts |
| `MLTTUniverses/LogicalRelation/NeutralParam.v` | written | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d`, `funred`, `reflect_Pi`, `sigred`, `hconv_fst`, `hconv_snd` and `reflect_Sig` |
| `MLTTUniverses/LogicalRelation/Neutral.v` | written | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d`, `reflectLR`, `neNfTermEq`, `var0conv` and `neu` |
| `MLTTUniverses/LogicalRelation/Inversion.v` | written | LogRel-Coq `theories/LogicalRelation/Inversion.v` and `theories/LogicalRelation/NormalRed.v` at `9ca549d`, `invLRU`, `invLRΠ`, `invLRΣ`, `normRedΠ` and `normRedΣ`, with ℕ, the empty type and identity types |
| `MLTTUniverses/LogicalRelation/InstKripke.v` | written | LogRel-Coq `theories/LogicalRelation/InstKripke.v` at `9ca549d`, `instKripke` and `instKripkeFam` |
| `MLTTUniverses/LogicalRelation/Introductions/Pi.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/{Poly,Pi,Application,SimpleArr}.v` at `9ca549d`, `mkParamRedTy`, `LRPiPoly`, `codSubst`, `appcongTerm` and `ArrRedTy` |
| `MLTTUniverses/LogicalRelation/Introductions/Lambda.v` | written | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, `lamPiRedTm`, `lamPiRedTm'` and `lamCongValid`, stated for the relation, the abstractions' conversion coming from η |
| `MLTTUniverses/LogicalRelation/Introductions/Eta.v` | written | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, `isLRFun_isWfFun`, `redtm_app_helper`, `ηeqEqTerm` and `etaValid`, stated for the relation |
| `MLTTUniverses/LogicalRelation/Conversion.v` | written | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d`, `irrLRConv`, from irrelevance, symmetry and transitivity |
| `MLTTUniverses/LogicalRelation/Introductions/Universe.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Universe.v` at `9ca549d`, `redUOne` and `UnivEq`, for Tarski universes at every level; the lifts of codes in `RedTmEq_U_intro_red`, `RedTmEq_U_El_lifts` and `RedTmEq_U_code` written here |
| `MLTTUniverses/LogicalRelation/Introductions/Nat.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Nat.v` at `9ca549d`, `natRed`, `natTermRed`, `zeroRed`, `succRed` and `natElimRedEq` |
| `MLTTUniverses/LogicalRelation/Introductions/Empty.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Empty.v` at `9ca549d`, `emptyRed`, `emptyTermRed` and `emptyElimRedEq` |
| `MLTTUniverses/LogicalRelation/Introductions/Sigma.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/{Poly,Sigma}.v` at `9ca549d`, `mkParamRedTy` for Σ, `redΣdom`, `redΣcodfst`, `fstRed` and `sndRed` |
| `MLTTUniverses/LogicalRelation/Introductions/SigmaPair.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/SigmaPair.v` at `9ca549d`, `pairFstRed`, `pairSndRed`, `mkPair_isLRPair`, `pairSigRedTm` and `pairCongRed` |
| `MLTTUniverses/LogicalRelation/Introductions/SigmaEta.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Sigma.v` at `9ca549d`, `sigEtaRed`, the projections transported to every weakening through the normal forms, and `theories/Validity/Introductions/Sigma.v`, `sigEtaValid`, stated for the relation |
| `MLTTUniverses/LogicalRelation/Introductions/Id.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Id.v` at `9ca549d`, `IdRed`, `IdCongRedU` and `reflCongRed0` |
| `MLTTUniverses/LogicalRelation/Introductions/IdElim.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Id.v` at `9ca549d`, `idElimPropCongRed` and `idElimCongRed` |
| `MLTTUniverses/LogicalRelation/Introductions/Codes.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Universe.v` and `theories/LogicalRelation/InstKripke.v` at `9ca549d`, `UnivEq` and `instKripkeFam`, for the codes of universes, Π and Σ |
| `MLTTUniverses/LogicalRelation/Introductions/Lift.v` | written | The lift of reducibly equal codes and the decoding of a lift, from the lifts recorded in the universe case and cumulativity |
| `MLTTUniverses/Validity/Validity.v` | written | McTT `theories/Core/Semantic/PER/Definitions.v` (`per_ctx_env`) and `theories/Core/Completeness/LogicalRelation/Definitions.v` (`rel_exp_under_ctx`) at `2643df3`, for substitutions into well-formed contexts, homogeneous in contexts |
| `MLTTUniverses/Validity/Properties.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3`, `per_ctx_env_right_irrel`, `per_ctx_env_left_irrel`, `per_ctx_env_sym` and `per_ctx_env_trans`; pointwise equality and weakening written here |
| `MLTTUniverses/Validity/Escape.v` | written | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d`, `soundCtxId`, `idSubst`, `escapeValidTy` and `escapeValidTm`, for D3's validity |
| `MLTTUniverses/Validity/Structural.v` | written | LogRel-Coq `theories/Validity/Irrelevance.v`, `Properties.v` and `Validity.v` (`validSnoc`) at `9ca549d`, symmetry, transitivity and conversion of valid judgments, for D3's validity; conversion of the last type of a context written here |
| `MLTTUniverses/Validity/Introductions/Var.v` | written | LogRel-Coq `theories/Validity/Introductions/Var.v` at `9ca549d`, for D3's validity |
| `MLTTUniverses/Validity/Introductions/Universe.v` | written | LogRel-Coq `theories/Validity/Introductions/Universe.v` at `9ca549d`, `UValid` and `univValid`, at every level; the lifts written here |
| `MLTTUniverses/Validity/Substitution.v` | written | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d`, `consSubst`, `liftSubst'`, `substS` and `substSTm`, for D3's validity |
| `MLTTUniverses/Validity/Introductions/Nat.v` | written | LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d`, `natValid`, `natValidU`, `zeroValid`, `succValid`, `natElimCongValid`, `natElimZeroValid` and `natElimSuccValid`; the validity of the successor case's type comes from Π's, as in LogRel-Coq |
| `MLTTUniverses/Validity/Introductions/Empty.v` | written | LogRel-Coq `theories/Validity/Introductions/Empty.v` at `9ca549d`, `emptyValid`, `emptyValidU` and `emptyElimCongValid` |
| `MLTTUniverses/Validity/Introductions/Pi.v` | written | LogRel-Coq `theories/Validity/Introductions/Pi.v`, `Application.v` and `SimpleArr.v` at `9ca549d`, `PiValid`, `PiValidU`, `appcongValid` and `simpleArrValid`, without the domain and codomain inversions that validity indexed by derivations needs |
| `MLTTUniverses/Validity/Introductions/Lambda.v` | written | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, `lamCongValid`, `lamValid` and `betaValid` |
| `MLTTUniverses/Validity/Introductions/Eta.v` | written | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, `etaValid` |
| `MLTTUniverses/Validity/Introductions/Sigma.v` | written | LogRel-Coq `theories/Validity/Introductions/Sigma.v` at `9ca549d`, `SigValid`, `SigValidU`, `fstValid` and `sndValid` |
| `MLTTUniverses/Validity/Introductions/SigmaPair.v` | written | LogRel-Coq `theories/Validity/Introductions/Sigma.v` at `9ca549d`, `pairFstValid`, `pairSndValid` and `pairCongValid`, pairs taking the annotations of D3's `TermPairCong` |
| `MLTTUniverses/Validity/Introductions/SigmaEta.v` | written | LogRel-Coq `theories/Validity/Introductions/Sigma.v` at `9ca549d`, `sigEtaValid`, without validity of the Σ type's parts |
| `MLTTUniverses/Validity/Introductions/Id.v` | written | LogRel-Coq `theories/Validity/Introductions/Id.v` at `9ca549d`, `IdValid`, `IdValidU` and `reflValid` |
| `MLTTUniverses/Validity/Introductions/IdElim.v` | written | LogRel-Coq `theories/Validity/Introductions/Id.v` at `9ca549d`, `substIdElimMotive`, `IdElimValid` and `IdElimReflValid`, the right motive's context obtained by conversion of the last types of a context |
| `MLTTUniverses/Validity/Expansion.v` | written | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d`, `redSubstValid`, for D3's validity |
| `MLTTUniverses/Validity/Introductions/Decoding.v` | written | The code `cU` and the computation rules of decoding, by weak-head expansion as in LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d` (`natElimZeroValid`) |
| `MLTTUniverses/Validity/Introductions/LiftCodes.v` | written | The computation rules of lifts, by weak-head expansion as in LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d` (`natElimZeroValid`) |
| `MLTTUniverses/Fundamental/Definitions.v` | written | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, `FundCon` to `FundTmEq`, asking for a level instead of validity derivations |
| `MLTTUniverses/Fundamental/CasesTyping.v` | written | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, the cases for contexts, types and terms; the cases for codes are new |
| `MLTTUniverses/Fundamental/CasesConv.v` | written | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, the cases for conversion of types and of terms of functions, natural numbers and the empty type, and the equivalence rules; the cases for decoding are new |
| `MLTTUniverses/Fundamental/CasesConvSigId.v` | written | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, the cases for conversion of terms of Σ and identity types |
| `MLTTUniverses/Fundamental/CasesConvCodes.v` | written | the cases for conversion of codes and their lifts, new with D3's universes, in the shape of LogRel-Coq `theories/Fundamental.v` at `9ca549d` |
| `MLTTUniverses/Fundamental/Fundamental.v` | written | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, `Fundamental`, by D3's mutual induction on derivations |
| `MLTTUniverses/TypingProperties/SubstitutionConv.v` | adapted | LogRel-Coq at `9ca549d`: `Fundamental_subst_conv` in `theories/Fundamental.v`, rewritten for D3's validity as `VCtx_ConvSubst`; `_typing_subst` in `theories/TypingProperties/Substitution.v`; `subst_refl` and `typing_subst1` in `theories/TypingProperties/SubstConsequences.v`; conclusions stated as `inhabited` |
| `MLTTUniverses/TypingProperties/TypeConstructors.v` | adapted | LogRel-Coq at `9ca549d`: `type_hd_view` in `theories/TypingProperties/PropertiesDefinition.v`, here a match on the types; `_ty_conv_inj` in `theories/TypingProperties/LogRelConsequences.v`, by cases on the derivation of D3's relation; `prod_ty_inj`, `sig_ty_inj` and `id_ty_inj` in `theories/TypingProperties/TypeInjectivityConsequences.v`; `univ_ty_inj` written here |
| `MLTTUniverses/TypingProperties/Boundary.v` | written | following the corollaries `boundary_tm`, `boundary_ty_conv_l` and the like of LogRel-Coq `theories/TypingProperties/Boundary.v` at `9ca549d`, proved by escape of D3's fundamental lemma instead of by induction |
| `MLTTUniverses/TypingProperties/SubjectReduction.v` | adapted | LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`, its section `SubjectReduction`; the cases of decoding and lifts, and the generation helpers, written here |
| `MLTTUniverses/TypingProperties/NormalisationDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/NormalisationDefinition.v`, from LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d`; unchanged but for its imports |
| `MLTTUniverses/TypingProperties/Normalisation.v` | written | following the corollaries `_tm_norm` and `_ty_norm` of LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, read off the relation at the declarative instance rather than at a second instance |
| `MLTTUniverses/TypingProperties/NormalisationType.v` | written | following the Type-valued normalisation of LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, through `MLTTSigmaId/TypingProperties/Normalisation.v`; decidability of reduction and the recursion on accessibility written here; added 2026-10-20 |
| `MLTTUniverses/TypingProperties/Consistency.v` | written | following LogRel-Coq `theories/TypingProperties/NormalisationConsequences.v` at `9ca549d`, its section `Consistency`; the term related at the empty type by the fundamental lemma rather than normalised |
| `MLTTUniverses/TypingProperties/Canonicity.v` | written | following `MLTTSigmaId/TypingProperties/Canonicity.v`, with the conversion under `inhabited` |
| `MLTTUniverses/TypingProperties/Stability.v` | adapted | `MLTTSigmaId/TypingProperties/Stability.v` and `SubstConsequences.v`, from LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d` (`ctx_refl`, `conv_well_subst1`, `_stability1`, `_conv_well_subst`, sections `Stability` and `ElimSuccHyp`); from D3's `typing_subst`, with no class parameter |
| `MLTTUniverses/TypingProperties/ConvCtx.v` | adapted | `MLTTSigmaId/TypingProperties/ConvCtx.v`, from LogRel-Coq `theories/TypingProperties/Stability.v` at `9ca549d` (sections `ConvCtx` and `TypingStronger`) and `_idElimMotiveCtxConv` of `theories/TypingProperties/Boundary.v`; conclusions stated as `inhabited`; `conv_ctx_wf` written here |
| `MLTTUniverses/TypingProperties/TypeUniqueness.v` | written | following the generation lemma and injectivity of type constructors of LogRel-Coq at `9ca549d`, as adapted for D3; added 2026-10-20 |
| `MLTTUniverses/AlgorithmicJudgments.v` | adapted | `MLTTSigmaId/AlgorithmicJudgments.v`, from LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d`; the rules of universes, decodings, codes and lifts, replacing those of types as terms, written here; added 2026-10-20 |
| `MLTTUniverses/AlgorithmicInstances.v` | adapted | `MLTTSigmaId/AlgorithmicInstances.v`, from the same file; unchanged but for its imports; added 2026-10-20 |
| `MLTTUniverses/AlgorithmicExamples.v` | written | The algorithmic rules of LogRel-Coq, as adapted here, at universes, decodings, codes and lifts; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvProperties.v` | adapted | `MLTTSigmaId/Algorithmic/ConvProperties.v`, from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`; its section TermTypeConv, for a universe à la Russell, replaced by `algo_conv_neu_el` and `algo_conv_tm_el`, written here; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvWeakening.v` | adapted | `MLTTSigmaId/Algorithmic/ConvWeakening.v`, from the same file, section ConvWk; the cases of universes, decodings, codes and lifts written here; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/TypingWeakening.v` | adapted | `MLTTSigmaId/Algorithmic/TypingWeakening.v`, from LogRel-Coq `theories/Algorithmic/AlgorithmicTypingProperties.v` at `9ca549d`; the cases of codes and lifts written here, and determinism proved by one inversion for every rule; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvSoundness.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariants*.v` and `ConvSoundness.v`, from LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` (sections Invariants and ConvSoundness); one induction with `inhabited` conclusions, the neutral cases through `type_uniq`; the cases of universes, decodings, codes and lifts written here; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/TypingSoundness.v` | adapted | `MLTTSigmaId/Algorithmic/TypingSoundness.v`, from LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` (from `BundledTypingInduction` to the end); one induction with `inhabited` conclusions, uniqueness through `type_uniq`; the cases of universes, decodings, codes and lifts written here; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvConvBasics.v` | written | for `ConvConv.v`, whose D2 counterpart uses Type-valued declarative facts: a decidable type that is inhabited has an element, the decision of `in_ctx`, the head of a weak-head normal type read off its conversion (`ty_conv_inj`), weak-head normal forms in Type (`normalising_type`), and declarative facts across convertible contexts; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvConv.v` | adapted | `MLTTSigmaId/Algorithmic/ConvConv.v`, from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d` (section AlgoConvConv); one induction with `inhabited` declarative premises instead of D2's bundled one, the Type-valued output computed through `ConvConvBasics.v`; the cases of universes, decodings, codes and lifts written here; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvSymmetry.v` | adapted | `MLTTSigmaId/Algorithmic/ConvSymmetry.v`, from LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d` (section Symmetry); one induction with `inhabited` declarative premises, as in `ConvConv.v`, a change of type by `algo_conv_retype`; the cases of universes, decodings, codes and lifts written here; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvTransitivityBasics.v` | written | for `ConvTransitivity.v`, whose D2 counterpart reads these facts off bundled invariants: derivations moved to a convertible context, the declarative facts of J's neutral conversion, the output types of chained neutral conversions related by uniqueness of types, and a tactic discarding impossible inversion cases; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvTransitivity.v` | adapted | `MLTTSigmaId/Algorithmic/ConvTransitivity.v`, from LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d` (section Transitivity); one context instead of two convertible ones, the second derivation moved by `ConvConv.v`, `inhabited` premises, neutral output types related by uniqueness of types; the cases of universes, decodings, codes and lifts written here; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/IntermediateData.v` | adapted | `MLTTSigmaId/Algorithmic/Bundled.v` and `BundledInstances.v`, from LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` (the bundled conversion records and module BundledIntermediateData); one intermediate tag `ai` over declarative typing and reduction instead of D2's `bn` and `bni`, well-typedness `inhabited`; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/IntermediateConv.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInstances.v` and `IntermediateConv.v`, from LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d` (ConvTypeAlgProperties, ConvTermAlgProperties and their intermediate counterparts); each field proved once, at `ai`; the fields of universes, decodings and codes written here; added 2026-10-20 |

## MLTTUnivalence

D4, D3 with univalence and propositional resizing assumed as variables
in the context. Its terms and judgments are D3's, imported from
`MLTTUniverses`; the axioms are written here, following the HoTT book
(Univalent Foundations Program, 2013). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTUnivalence/Axioms.v` | written | HoTT book sections 3.5 and 4.4 and Theorem 5.8.4: contractibility, propositions, fibres, equivalences, univalence as contractibility of the type of equivalences, resizing, and the context `axioms n` |
| `MLTTUnivalence/AxiomsTyping.v` | written | The same statements, well formed at every instance of D3's generic typing interface |
| `MLTTUnivalence/Weakening.v` | written | Where the axioms sit in `axioms n`, and that they are variables of their types in every well-formed context of D4 |
| `MLTTUnivalence/Examples.v` | written | The same statements, at the declarative instance, and under weakening |
| `MLTTUnivalence/Metatheory.v` | written | D3's substitution, subject reduction and weak-head normalization, applied in a context of D4 at the declarative instance |

## MLTTTarget

D5, the target: D4 with unit, booleans and binary sums. Its Spec is
D3's, restated in `MLTTTarget/` with the new formers, so it is adapted
from LogRel-Coq at `9ca549d553bd41a6c00efb0655d23fa9a8dabd48`, MIT,
notice in `licenses/LogRel-Coq.txt`, as D3's files adapt it; unit,
booleans, sums and their codes are written here. D4's context of
axioms is restated over D5's terms, written here following the HoTT
book (Univalent Foundations Program, 2013), as for D4. D1's files that do not
mention terms are imported from `LibLogRel`, as for D3.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTTarget/AutoSubst/Ast.v` | adapted | `MLTTUniverses/AutoSubst/Ast.v`, from LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` (generated by Autosubst 2); unit, booleans, sums and their codes written here in the same form |
| `MLTTTarget/AutoSubst/AstSubst.v` | adapted | `MLTTUniverses/AutoSubst/AstSubst.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstExt.v` | adapted | `MLTTUniverses/AutoSubst/AstExt.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstComp.v` | adapted | `MLTTUniverses/AutoSubst/AstComp.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstCompSubst.v` | adapted | `MLTTUniverses/AutoSubst/AstCompSubst.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstLaws.v` | adapted | `MLTTUniverses/AutoSubst/AstLaws.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstNotations.v` | adapted | `MLTTUniverses/AutoSubst/AstNotations.v`, from the same file |
| `MLTTTarget/AutoSubst/Extra.v` | adapted | `MLTTUniverses/AutoSubst/Extra.v`, from LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d`; the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19 |
| `MLTTTarget/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTTTarget/Notations.v` | adapted | `MLTTUniverses/Notations.v`, from LogRel-Coq `theories/Notations.v` at `9ca549d`; the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class` |
| `MLTTTarget/Syntax/NormalForms.v` | adapted | `MLTTUniverses/Syntax/NormalForms.v`, from LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d`; the normal forms of unit, booleans and sums, `isBool` and `isSum` written here |
| `MLTTTarget/Syntax/NormalFormsCanonical.v` | adapted | `MLTTUniverses/Syntax/NormalFormsCanonical.v`, from the same file; the canonical forms and destructors of booleans and sums written here |
| `MLTTTarget/Syntax/NormalFormsRen.v` | adapted | `MLTTUniverses/Syntax/NormalFormsRen.v`, from the same file; `isBool_ren` and `isSum_ren` written here |
| `MLTTTarget/Syntax/Weakening.v` | adapted | `MLTTUniverses/Syntax/Weakening.v`, from LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d` |
| `MLTTTarget/Syntax/WeakeningSimpl.v` | adapted | `MLTTUniverses/Syntax/WeakeningSimpl.v`, from the same file |
| `MLTTTarget/Syntax/WeakeningLemmas.v` | adapted | `MLTTUniverses/Syntax/WeakeningLemmas.v`, from the same file; `wk_boolElim` and `wk_sumElim` written here |
| `MLTTTarget/Syntax/UntypedReduction.v` | adapted | `MLTTUniverses/Syntax/UntypedReduction.v`, from LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d`; the reductions of booleans, sums and their codes written here |
| `MLTTTarget/Syntax/UntypedReductionLemmas.v` | adapted | `MLTTUniverses/Syntax/UntypedReductionLemmas.v`, from the same file; `redalg_boolElim` and `redalg_sumElim` written here |
| `MLTTTarget/Syntax/All.v` | adapted | `MLTTUniverses/Syntax/All.v`, from LogRel-Coq `theories/Syntax/All.v` at `9ca549d` |
| `MLTTTarget/DeclarativeTyping.v` | adapted | `MLTTUniverses/DeclarativeTyping.v`, from LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d`; the rules of unit (with η), booleans, sums and their codes written here |
| `MLTTTarget/DeclarativeInstances.v` | adapted | `MLTTUniverses/DeclarativeInstances.v`, from the same file; the neutral conversion of the eliminators of booleans and sums written here |
| `MLTTTarget/DeclarativeInduction.v` | adapted | `MLTTUniverses/DeclarativeInduction.v`, from the same file; the generation data of the new formers and `sum_ty_inv` written here |
| `MLTTTarget/Examples.v` | written | `MLTTUniverses/Examples.v`, unchanged but for its imports; since 2026-10-20 the examples of the universes are in `ExamplesUniverses.v` |
| `MLTTTarget/ExamplesUniverses.v` | written | `MLTTUniverses/ExamplesUniverses.v`, unchanged but for its imports |
| `MLTTTarget/ExamplesUnitBoolSum.v` | written | The rules of unit, booleans, sums and their codes in `MLTTTarget/DeclarativeTyping.v` |
| `MLTTTarget/GenericTyping.v` | adapted | `MLTTUniverses/GenericTyping.v`, from LogRel-Coq `theories/GenericTyping.v` at `9ca549d`; since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions and pairs in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v` |
| `MLTTTarget/GenericTypingProperties.v` | adapted | `MLTTUniverses/GenericTypingProperties.v`, from the same file; the fields of unit, booleans, sums and their codes written here; since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v` |
| `MLTTTarget/GenericTypingBundle.v` | adapted | `MLTTUniverses/GenericTypingBundle.v`, from the same file; the neutral conversion and reductions of the eliminators of booleans and sums, and the reductions of decoding and lifts of the new codes, written here |
| `MLTTTarget/GenericTypingRenToWk.v` | adapted | `MLTTUniverses/GenericTypingRenToWk.v`, from the same file; since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v` |
| `MLTTTarget/GenericConsequences.v` | adapted | `MLTTUniverses/GenericConsequences.v`, from the same file; since 2026-10-19 `well_typed_well_formed` and `well_formed_well_typed` are in `LibLogRel/GenericJudgments.v`; the meta-conversion lemmas are in `LibLogRel/GenericProperties.v` |
| `MLTTTarget/GenericDerived.v` | adapted | `MLTTUniverses/GenericDerived.v`, from the same file |
| `MLTTTarget/GenericDerivedComp.v` | adapted | `MLTTUniverses/GenericDerivedComp.v`, from the same file |
| `MLTTTarget/GenericDeterminism.v` | adapted | `MLTTUniverses/GenericDeterminism.v`, from the same file |
| `MLTTTarget/GenericAll.v` | adapted | `MLTTUniverses/GenericAll.v`, from LogRel-Coq `theories/GenericTyping.v` at `9ca549d` |
| `MLTTTarget/TypingProperties/WeakeningCases.v` | adapted | `MLTTUniverses/TypingProperties/WeakeningCases.v`, from LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d` |
| `MLTTTarget/TypingProperties/WeakeningCasesUniv.v` | written | `MLTTUniverses/TypingProperties/WeakeningCasesUniv.v`, unchanged but for its imports |
| `MLTTTarget/TypingProperties/WeakeningCasesSum.v` | written | The cases of `typing_wk` for booleans and sums, in the form of the cases of LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d` |
| `MLTTTarget/TypingProperties/DeclarativeProperties.v` | adapted | `MLTTUniverses/TypingProperties/DeclarativeProperties.v`, from the same LogRel-Coq file; the cases of unit, booleans, sums and their codes written here |
| `MLTTTarget/TypingProperties/DeclarativeBoundaries.v` | adapted | `MLTTUniverses/TypingProperties/DeclarativeBoundaries.v`, from the same file |
| `MLTTTarget/TypingProperties/WeakDeclarativeInstance.v` | adapted | `MLTTUniverses/TypingProperties/WeakDeclarativeInstance.v`, from the same file; the fields of unit, booleans, sums and their codes written here |
| `MLTTTarget/TypingProperties/Examples.v` | written | `MLTTUniverses/TypingProperties/Examples.v`, with weakening of the eliminator of sums and of η for unit |
| `MLTTTarget/Axioms.v` | written | `MLTTUnivalence/Axioms.v`, restated over D5's terms: HoTT book sections 3.5 and 4.4 and Theorem 5.8.4 |
| `MLTTTarget/AxiomsTyping.v` | written | `MLTTUnivalence/AxiomsTyping.v`, at every instance of D5's generic typing interface |
| `MLTTTarget/AxiomsWeakening.v` | written | `MLTTUnivalence/Weakening.v`: where the axioms sit in `axioms n`, and that they are variables of their types in every well-formed context of D5 |
| `MLTTTarget/ExamplesAxioms.v` | written | `MLTTUnivalence/Examples.v`, with univalence at the code of a sum |

## MLTTSigmaId_WeakJ

D2-W, the variant of D2 with weak J. Its Spec is D2's, restated in
`MLTTSigmaId_WeakJ/`, so it is adapted from LogRel-Coq at `9ca549d553bd41a6c00efb0655d23fa9a8dabd48`,
MIT, notice in `licenses/LogRel-Coq.txt`, as D2's files adapt it.
Weak J is written here: J's computation rule and reductions are
removed, so J is neutral, and the term `tIdElimComp` proves the
computation rule propositionally. D1's files that do not mention terms
are imported from `LibLogRel`, as for D2.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTSigmaId_WeakJ/AutoSubst/Ast.v` | adapted | `MLTTSigmaId/AutoSubst/Ast.v`, from LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` (generated by Autosubst 2); `tIdElimComp` written here in the same form |
| `MLTTSigmaId_WeakJ/AutoSubst/AstSubst.v` | adapted | `MLTTSigmaId/AutoSubst/AstSubst.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstExt.v` | adapted | `MLTTSigmaId/AutoSubst/AstExt.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstComp.v` | adapted | `MLTTSigmaId/AutoSubst/AstComp.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstCompSubst.v` | adapted | `MLTTSigmaId/AutoSubst/AstCompSubst.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstLaws.v` | adapted | `MLTTSigmaId/AutoSubst/AstLaws.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstNotations.v` | adapted | `MLTTSigmaId/AutoSubst/AstNotations.v`, from the same file |
| `MLTTSigmaId_WeakJ/AutoSubst/Extra.v` | adapted | `MLTTSigmaId/AutoSubst/Extra.v`, from LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d`; the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19 |
| `MLTTSigmaId_WeakJ/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTTSigmaId_WeakJ/Notations.v` | adapted | `MLTTSigmaId/Notations.v`, from LogRel-Coq `theories/Notations.v` at `9ca549d`; the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class` |
| `MLTTSigmaId_WeakJ/Syntax/NormalForms.v` | adapted | `MLTTSigmaId/Syntax/NormalForms.v`, from LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d`; J and `tIdElimComp` neutral whatever their arguments, written here |
| `MLTTSigmaId_WeakJ/Syntax/NormalFormsCanonical.v` | adapted | `MLTTSigmaId/Syntax/NormalFormsCanonical.v`, from the same file; J removed from the stacks |
| `MLTTSigmaId_WeakJ/Syntax/NormalFormsRen.v` | adapted | `MLTTSigmaId/Syntax/NormalFormsRen.v`, from the same file |
| `MLTTSigmaId_WeakJ/Syntax/Weakening.v` | adapted | `MLTTSigmaId/Syntax/Weakening.v`, from LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d` |
| `MLTTSigmaId_WeakJ/Syntax/WeakeningSimpl.v` | adapted | `MLTTSigmaId/Syntax/WeakeningSimpl.v`, from the same file |
| `MLTTSigmaId_WeakJ/Syntax/WeakeningLemmas.v` | adapted | `MLTTSigmaId/Syntax/WeakeningLemmas.v`, from the same file; `wk_idElimComp` written here |
| `MLTTSigmaId_WeakJ/Syntax/UntypedReduction.v` | adapted | `MLTTSigmaId/Syntax/UntypedReduction.v`, from LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d`; J's reductions removed |
| `MLTTSigmaId_WeakJ/Syntax/UntypedReductionLemmas.v` | adapted | `MLTTSigmaId/Syntax/UntypedReductionLemmas.v`, from the same file; `redalg_idElim` removed |
| `MLTTSigmaId_WeakJ/Syntax/All.v` | adapted | `MLTTSigmaId/Syntax/All.v`, from LogRel-Coq `theories/Syntax/All.v` at `9ca549d` |
| `MLTTSigmaId_WeakJ/DeclarativeTyping.v` | adapted | `MLTTSigmaId/DeclarativeTyping.v`, from LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d`; J's computation rule removed, the rules of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/DeclarativeInstances.v` | adapted | `MLTTSigmaId/DeclarativeInstances.v`, from the same file; the neutral conversion of J, comparing its last argument by conversion, and of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/DeclarativeInduction.v` | adapted | `MLTTSigmaId/DeclarativeInduction.v`, from the same file; the generation data of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Examples.v` | written | `MLTTSigmaId/Examples.v`, with the examples of identity types replaced by those of weak J |
| `MLTTSigmaId_WeakJ/GenericTyping.v` | adapted | `MLTTSigmaId/GenericTyping.v`, from LogRel-Coq `theories/GenericTyping.v` at `9ca549d`; since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions and pairs in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v` |
| `MLTTSigmaId_WeakJ/GenericTypingProperties.v` | adapted | `MLTTSigmaId/GenericTypingProperties.v`, from the same file; the typing field of `tIdElimComp` written here; since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v`, and the fields of `WfTypeProperties`, `TypingProperties`, `ConvTypeProperties` and `ConvTermProperties` that mention no term constructor but the universe are the classes `WfTypeBaseProperties` and `TypingBaseProperties` in `LibLogRel/TypingBaseProperties.v`, `ConvTypeBaseProperties` in `LibLogRel/ConvTypeBaseProperties.v` and `ConvTermBaseProperties` in `LibLogRel/ConvTermBaseProperties.v`, named here for the terms; since 2026-10-19 `WfTypeProperties` and `ConvTypeProperties` are in `LibLogRel/SigIdTypeProperties.v` and `ConvTermProperties` in `LibLogRel/SigIdConvTermProperties.v`, and this file names them for its terms; since 2026-10-19 `TypingProperties` is D2's, in `LibLogRel/SigIdTypingProperties.v`, named here for the terms, and the typing field of `tIdElimComp` is the class `TypingIdElimCompProperties` |
| `MLTTSigmaId_WeakJ/GenericTypingBundle.v` | adapted | `MLTTSigmaId/GenericTypingBundle.v`, from the same file; J's reductions removed, the neutral conversion of J and `tIdElimComp`, and the bundle's field for the typing of `tIdElimComp`, written here; since 2026-10-19 `RedTypeProperties` is in `LibLogRel/RedTypeProperties.v`, and the fields of `ConvNeuProperties` and `RedTermProperties` that mention no term constructor are the classes `ConvNeuBaseProperties` and `RedTermBaseProperties` in `LibLogRel/ConvNeuBaseProperties.v` and `LibLogRel/RedTermBaseProperties.v`, all named here for the terms; since 2026-10-19 the fields of `ConvNeuProperties` but J's are in `LibLogRel/SigIdConvNeuProperties.v`, named here for the terms, and the neutral conversion of J is the class `ConvNeuIdElimProperties`; since 2026-10-19 `RedTermProperties` is in `LibLogRel/SigIdRedTermProperties.v`, named here for the terms |
| `MLTTSigmaId_WeakJ/GenericTypingRenToWk.v` | adapted | `MLTTSigmaId/GenericTypingRenToWk.v`, from the same file; since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v` |
| `MLTTSigmaId_WeakJ/GenericConsequences.v` | adapted | `MLTTSigmaId/GenericConsequences.v`, from the same file; since 2026-10-19 `well_typed_well_formed` and `well_formed_well_typed` are in `LibLogRel/GenericJudgments.v`; the meta-conversion lemmas are in `LibLogRel/GenericProperties.v`; the lemmas on well-formed reduction that need only `RedTypeProperties` or `RedTermBaseProperties` are in `LibLogRel/RedTypeProperties.v` and `LibLogRel/RedTermBaseProperties.v`; the other lemmas on well-typed reduction but `redtmwf_appwk` are in `LibLogRel/SigIdGenericConsequences.v` |
| `MLTTSigmaId_WeakJ/GenericDerived.v` | adapted | `MLTTSigmaId/GenericDerived.v`, from the same file; since 2026-10-19 `ty_var0`, `wft_simple_arr`, `convty_simple_arr`, `ty_simple_app`, `convneu_simple_app`, `ty_id`, `ty_id'` and `wft_wk1` are in `LibLogRel/SigIdGenericDerived.v` |
| `MLTTSigmaId_WeakJ/GenericDerivedComp.v` | adapted | `MLTTSigmaId/GenericDerivedComp.v`, from the same file |
| `MLTTSigmaId_WeakJ/GenericDeterminism.v` | adapted | `MLTTSigmaId/GenericDeterminism.v`, from the same file; since 2026-10-19 the lemmas `redtm_whnf` to `whredtm_whnf` but `redtmwf_det` are in `LibLogRel/GenericDeterminism.v`, and the instance `WhRedLaws_term` is written here |
| `MLTTSigmaId_WeakJ/GenericAll.v` | adapted | `MLTTSigmaId/GenericAll.v`, from LogRel-Coq `theories/GenericTyping.v` at `9ca549d` |
| `MLTTSigmaId_WeakJ/TypingProperties/WeakeningCases.v` | adapted | `MLTTSigmaId/TypingProperties/WeakeningCases.v`, from LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d`; the case of J's computation rule removed |
| `MLTTSigmaId_WeakJ/TypingProperties/WeakeningCasesIdComp.v` | written | The cases of `typing_wk` for `tIdElimComp`, in the form of the cases of J in `MLTTSigmaId/TypingProperties/WeakeningCases.v` |
| `MLTTSigmaId_WeakJ/TypingProperties/DeclarativeProperties.v` | adapted | `MLTTSigmaId/TypingProperties/DeclarativeProperties.v`, from the same LogRel-Coq file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/TypingProperties/DeclarativeBoundaries.v` | adapted | `MLTTSigmaId/TypingProperties/DeclarativeBoundaries.v`, from the same file |
| `MLTTSigmaId_WeakJ/TypingProperties/WeakDeclarativeInstance.v` | adapted | `MLTTSigmaId/TypingProperties/WeakDeclarativeInstance.v`, from the same file; J's reductions removed, the neutral conversion of J and `tIdElimComp`, and the instance `TypingIdElimCompDeclProperties`, written here |
| `MLTTSigmaId_WeakJ/TypingProperties/Examples.v` | written | `MLTTSigmaId/TypingProperties/Examples.v`, with weakening of `tIdElimComp` and of its congruence |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Prelude.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Prelude.v`, unchanged but for its imports, without the hint database `logrel`, `LRPack`, `LRPackAdequate`, `LRAdequate`, `WhRedTyRel`, `WhRedTm` and `WhRedTmRel`, which are in `LibLogRel/LogRelPrelude.v` since 2026-10-19; the classes are named here by abbreviations; it re-exports `LibLogRel/LogRelWhRedTy.v` and `LibLogRel/LogRelWhRedTm.v` and gives this system's instance of `WhTypeLaws` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Universe.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Universe.v`, unchanged but for its imports; since 2026-10-19 the levels, the records `URedTy`, `URedTm` and `URedTmEq`, and `URedTy.wfCtx` are in `LibLogRel/LogRelUniverse.v`, and the records are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Ne.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Ne.v`, unchanged but for its imports; since 2026-10-19 the records `neRedTy`, `neRedTmEq` and `NeNf.RedTmEq` and the lemma `NeNf.conv_` are in `LibLogRel/LogRelNe.v`, and `neRedTy` is named here by an abbreviation; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Poly.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Poly.v`, unchanged but for its imports; since 2026-10-19 its packs are in `LibLogRel/LogRelPoly.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Pi.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Pi.v`, unchanged but for its imports; since 2026-10-19 its definitions are in `LibLogRel/LogRelPi.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Sig.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Sig.v`, unchanged but for its imports; since 2026-10-19 its definitions are in `LibLogRel/LogRelSig.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Nat.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Nat.v`, unchanged but for its imports; since 2026-10-19 its record `NatRedTy`, the inductive `NatRedTmEq` and `NatPropEq` and their schemes are in `LibLogRel/LogRelNat.v`, which this file re-exports, and they are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`; since 2026-10-19 the access to weak-head normal forms of its terms, with `NatRedTmEqWhRed`, is in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Empty.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Empty.v`, unchanged but for its imports; since 2026-10-19 its records are in `LibLogRel/LogRelEmpty.v`, which this file re-exports, and they are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Id.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Id.v`, unchanged but for its imports; since 2026-10-19 its records and `IdPropEq` are in `LibLogRel/LogRelId.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Def.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Def.v`, unchanged but for its imports; since 2026-10-19 its definitions are in `LibLogRel/LogRelDef.v`, which this file re-exports; the term formers they take are the instances given in the system's `GenericTyping.v`; since 2026-10-19 the folding lemmas are in `LibLogRel/LogRelFold.v`, also re-exported, and `redTyRecFwd`, a headline theorem, is restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Helper.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Helper.v`, unchanged but for its imports; since 2026-10-19 the records `PolyRed` and `ParamRedTy`, `PiRedTy`, `SigRedTy`, `LRPi'` and `LRSig'` are in `LibLogRel/LogRelHelper.v`, which this file re-exports; since 2026-10-19 the instance `URedTmEqWhRedRel` is in `LibLogRel/LogRelWhRedTm.v`; since 2026-10-19 the access to weak-head normal forms of `PiRedTy` and its instance of `WhRedTyRel` are in `LibLogRel/LogRelWhRedTyHelper.v`, which this file re-exports; since 2026-10-19 `PiRedTmWhRed` and `PiRedTmWhRedRel` are in `LibLogRel/LogRelWhRedTmHelper.v`, which this file re-exports and whose class `WhTermLaws` it instantiates; since 2026-10-19 it instantiates the class `TermFormerLaws` of `LibLogRel/TermFormerLaws.v`, which transitivity uses |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/HelperSigId.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/HelperSigId.v`, unchanged but for its imports; since 2026-10-19 the record `IdRedTy`, with `IdRedTmEq`, `IdPropEq` and `LRId'`, is in `LibLogRel/LogRelHelperId.v`, which this file re-exports; since 2026-10-19 the access to weak-head normal forms of `SigRedTy` and `IdRedTy` and their instances of `WhRedTyRel` are in `LibLogRel/LogRelWhRedTyHelper.v`; since 2026-10-19 `SigRedTmWhRed`, `SigRedTmWhRedRel` and `IdRedTmWhRedRel` are in `LibLogRel/LogRelWhRedTmHelper.v` |
| `MLTTSigmaId_WeakJ/LogicalRelation.v` | adapted | `MLTTSigmaId/LogicalRelation.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Examples.v` | written | `MLTTSigmaId/LogicalRelation/Examples.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Induction.v` | adapted | `MLTTSigmaId/LogicalRelation/Induction.v`, unchanged but for its imports; since 2026-10-19 the principles are in `LibLogRel/LogRelInduction.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Inversion.v` | adapted | `MLTTSigmaId/LogicalRelation/Inversion.v`, unchanged but for its imports; since 2026-10-19 `whredTyLR`, `whredTmLR` and `whredL_conv` are in `LibLogRel/LogRelEscape.v`, and the inversion by the head of a weak-head normal type in `LibLogRel/LogRelInversion.v`, which this file re-exports with an instance of `TypeHeadLaws` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Escape.v` | adapted | `MLTTSigmaId/LogicalRelation/Escape.v`, unchanged but for its imports; since 2026-10-19 its lemmas and the tactic `escape` are in `LibLogRel/LogRelEscape.v`, which this file re-exports, and `escapeTm`, a headline theorem, is restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/IrrelevanceSigId.v` | adapted | `MLTTSigmaId/LogicalRelation/IrrelevanceSigId.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelIrrelevanceSigId.v`, which this file re-exports, and `irrΣ` and `irrId`, headline theorems, are restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/Irrelevance.v` | adapted | `MLTTSigmaId/LogicalRelation/Irrelevance.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelIrrelevance.v`, which this file re-exports, and `irrLR` and `cumLR`, headline theorems, are restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/SymmetryLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/SymmetryLemmas.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelSymmetry.v` (since 2026-10-20 `LogRelSymmetryLemmas.v` and `LogRelSymmetrySigId.v`), which this file re-exports, and `symLRΣ` and `symLRId`, headline theorems, are restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/Symmetry.v` | adapted | `MLTTSigmaId/LogicalRelation/Symmetry.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelSymmetry.v`, which this file re-exports since 2026-10-20, and `symLR`, a headline theorem, is restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/TransitivityLemmas.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityLemmas.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityLemmasSigId.v` | adapted | `MLTTSigmaId/LogicalRelation/TransitivityLemmasSigId.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityLemmasSigId.v`, which this file re-exports, and `transLRΣ` and `transLRId`, headline theorems, are restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/Transitivity.v` | adapted | `MLTTSigmaId/LogicalRelation/Transitivity.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivity.v`, which this file re-exports, and `transLR`, a headline theorem, is restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityConsequences.v` | adapted | `MLTTSigmaId/LogicalRelation/TransitivityConsequences.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityConsequences.v`, which this file re-exports, with the instance `TypeHeadLaws_term` they need; the instances and `perLRTm`, a headline theorem, are restated here |
| `MLTTSigmaId_WeakJ/LogicalRelation/WeakeningLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/WeakeningLemmas.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Weakening.v` | adapted | `MLTTSigmaId/LogicalRelation/Weakening.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/NeutralLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/NeutralLemmas.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Neutral.v` | adapted | `MLTTSigmaId/LogicalRelation/Neutral.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/InstKripke.v` | ported | `MLTTSigmaId/LogicalRelation/InstKripke.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/ReductionLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/ReductionLemmas.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelReductionLemmas.v`, as in D2 |
| `MLTTSigmaId_WeakJ/LogicalRelation/Reduction.v` | adapted | `MLTTSigmaId/LogicalRelation/Reduction.v`, unchanged but for its imports; since 2026-10-19 the lemmas are in `LibLogRel/LogRelReduction.v`, as in D2 |
| `MLTTSigmaId_WeakJ/LogicalRelation/NormalRed.v` | adapted | `MLTTSigmaId/LogicalRelation/NormalRed.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Properties.v` | adapted | `MLTTSigmaId/LogicalRelation/Properties.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Universe.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Universe.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Poly.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Poly.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Pi.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Pi.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Application.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Application.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/SimpleArr.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/SimpleArr.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Nat.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Nat.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Empty.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Empty.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Sigma.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Sigma.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/SigmaPair.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/SigmaPair.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Id.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Id.v`, with J and `tIdElimComp` reducible by reflection, as neutrals |
| `MLTTSigmaId_WeakJ/Validity/Validity.v` | adapted | `MLTTSigmaId/Validity/Validity.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Induction.v` | adapted | `MLTTSigmaId/Validity/Induction.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Irrelevance.v` | adapted | `MLTTSigmaId/Validity/Irrelevance.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/IrrelevancePER.v` | adapted | `MLTTSigmaId/Validity/IrrelevancePER.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Properties.v` | adapted | `MLTTSigmaId/Validity/Properties.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Escape.v` | adapted | `MLTTSigmaId/Validity/Escape.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/ValidityTactics.v` | adapted | `MLTTSigmaId/Validity/ValidityTactics.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/ValidityTacticsMore.v` | adapted | `MLTTSigmaId/Validity/ValidityTacticsMore.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Universe.v` | adapted | `MLTTSigmaId/Validity/Introductions/Universe.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Var.v` | adapted | `MLTTSigmaId/Validity/Introductions/Var.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Poly.v` | adapted | `MLTTSigmaId/Validity/Introductions/Poly.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Pi.v` | adapted | `MLTTSigmaId/Validity/Introductions/Pi.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Application.v` | adapted | `MLTTSigmaId/Validity/Introductions/Application.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Lambda.v` | adapted | `MLTTSigmaId/Validity/Introductions/Lambda.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Eta.v` | adapted | `MLTTSigmaId/Validity/Introductions/Eta.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/SimpleArr.v` | adapted | `MLTTSigmaId/Validity/Introductions/SimpleArr.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Nat.v` | adapted | `MLTTSigmaId/Validity/Introductions/Nat.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Empty.v` | adapted | `MLTTSigmaId/Validity/Introductions/Empty.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Sigma.v` | adapted | `MLTTSigmaId/Validity/Introductions/Sigma.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/SigmaPair.v` | adapted | `MLTTSigmaId/Validity/Introductions/SigmaPair.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Id.v` | adapted | `MLTTSigmaId/Validity/Introductions/Id.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/IdElim.v` | adapted | `MLTTSigmaId/Validity/Introductions/IdElim.v`, with the validity of `tIdElimComp` in place of J's computation rule |
| `MLTTSigmaId_WeakJ/Fundamental/Definitions.v` | adapted | `MLTTSigmaId/Fundamental/Definitions.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Fundamental/Cases.v` | adapted | `MLTTSigmaId/Fundamental/Cases.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Fundamental/CasesConv.v` | adapted | `MLTTSigmaId/Fundamental/CasesConv.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Fundamental/CasesSig.v` | adapted | `MLTTSigmaId/Fundamental/CasesSig.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Fundamental/CasesId.v` | adapted | `MLTTSigmaId/Fundamental/CasesId.v`, with the cases of `tIdElimComp` (`FundTmIdElimComp`, `FundTmEqIdElimComp`) in place of `FundTmEqIdElimRefl` |
| `MLTTSigmaId_WeakJ/Fundamental/Fundamental.v` | adapted | `MLTTSigmaId/Fundamental/Fundamental.v`, with the cases of `tIdElimComp` in place of J's computation rule |
| `MLTTSigmaId_WeakJ/TypingProperties/NormalisationDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/NormalisationDefinition.v`, from LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d`; unchanged but for its imports; the record `normalising` is in `LibLogRel/NormalisationDefinition.v` since 2026-10-19 and named here by an abbreviation |
| `MLTTSigmaId_WeakJ/TypingProperties/DeepNormDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/DeepNormDefinition.v`, from the same LogRel-Coq file; the cases of J and `tIdElimComp` as deep neutrals written here |
| `MLTTSigmaId_WeakJ/TypingProperties/DeepNormProperties.v` | adapted | `MLTTSigmaId/TypingProperties/DeepNormProperties.v`, from the same LogRel-Coq file; the cases of J and `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/TypingProperties/PropertiesDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/PropertiesDefinition.v`, from LogRel-Coq `theories/TypingProperties/PropertiesDefinition.v` at `9ca549d`, with the class `DeepNormalisation`; the case of `tIdElimComp` in `ne_view` written here; `TypeReductionComplete`, `ConvNeutralConv`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies` are in `LibLogRel/PropertiesDefinition.v` since 2026-10-19 and named here by abbreviations |
| `MLTTSigmaId_WeakJ/TypingProperties/Substitution.v` | adapted | `MLTTSigmaId/TypingProperties/Substitution.v`, from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`; the instance `TypingSubstLogRel`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/SubstConsequences.v` | ported | `MLTTSigmaId/TypingProperties/SubstConsequences.v`, from LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/Stability.v` | ported | `MLTTSigmaId/TypingProperties/Stability.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/Boundary.v` | adapted | `MLTTSigmaId/TypingProperties/Boundary.v`, from the same file; the case of J's computation rule removed, the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/TypingProperties/ConvCtx.v` | ported | `MLTTSigmaId/TypingProperties/ConvCtx.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/TypeConstructors.v` | adapted | `MLTTSigmaId/TypingProperties/TypeConstructors.v`, from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/TypeInjectivity.v` | ported | `MLTTSigmaId/TypingProperties/TypeInjectivity.v`, from LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/SubjectReduction.v` | adapted | `MLTTSigmaId/TypingProperties/SubjectReduction.v`, from the same file; the cases of J removed |
| `MLTTSigmaId_WeakJ/TypingProperties/NormalisationInstance.v` | adapted | `MLTTSigmaId/TypingProperties/NormalisationInstance.v`, from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`; J's reduction removed, the neutral conversion of J and `tIdElimComp`, and the instance `TypingIdElimCompNfProperties`, written here |
| `MLTTSigmaId_WeakJ/TypingProperties/Normalisation.v` | adapted | `MLTTSigmaId/TypingProperties/Normalisation.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/NeutralConv.v` | adapted | `MLTTSigmaId/TypingProperties/NeutralConv.v`, from LogRel-Coq `theories/TypingProperties/NeutralConvProperties.v` at `9ca549d`; J's last argument compared by conversion, the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/TypingProperties/NeutralConvPER.v` | adapted | `MLTTSigmaId/TypingProperties/NeutralConvPER.v`, from the same file; J's last argument compared by conversion, `idElimComp_ty_conv` and the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/TypingProperties/DeclarativeInstance.v` | adapted | `MLTTSigmaId/TypingProperties/DeclarativeInstance.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/WhClassification.v` | adapted | `MLTTSigmaId/TypingProperties/WhClassification.v`, from LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`, its section `WhClassification`; the lemma `idElimConv` is left out |
| `MLTTSigmaId_WeakJ/AlgorithmicJudgments.v` | adapted | `MLTTSigmaId/AlgorithmicJudgments.v`, from LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d`; J's neutral conversion compares its parameters and last argument by conversion, the rules of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AlgorithmicInstances.v` | adapted | `MLTTSigmaId/AlgorithmicInstances.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/AlgorithmicExamples.v` | written | `MLTTSigmaId/AlgorithmicExamples.v`, with examples of J on `refl` and of `tIdElimComp` |
| `MLTTSigmaId_WeakJ/Algorithmic/Bundled.v` | adapted | `MLTTSigmaId/Algorithmic/Bundled.v`, from LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/BundledInstances.v` | adapted | `MLTTSigmaId/Algorithmic/BundledInstances.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariants.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariants.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariantsElim.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariantsElim.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariantsTerm.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariantsTerm.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariantsSigId.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariantsSigId.v`, from the same file; the invariants of J, which compare its parameters and last argument by conversion, and of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/BundledConv.v` | adapted | `MLTTSigmaId/Algorithmic/BundledConv.v`, from the same file; the cases of J and `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvSoundness.v` | adapted | `MLTTSigmaId/Algorithmic/ConvSoundness.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/BundledTyping.v` | adapted | `MLTTSigmaId/Algorithmic/BundledTyping.v`, from the same file; the case of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/TypingSoundness.v` | adapted | `MLTTSigmaId/Algorithmic/TypingSoundness.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/Soundness.v` | written | `MLTTSigmaId/Algorithmic/Soundness.v`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvWeakening.v` | adapted | `MLTTSigmaId/Algorithmic/ConvWeakening.v`, from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`, its section `ConvWk`; the cases of J and `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvProperties.v` | adapted | `MLTTSigmaId/Algorithmic/ConvProperties.v`, from the same file, its sections `AlgoConvWh`, `AlgoConvDet` and `TermTypeConv` and the two expansion lemmas; the cases of J and `tIdElimComp` in `AlgoConvDet` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvConv.v` | adapted | `MLTTSigmaId/Algorithmic/ConvConv.v`, from the same file, its section `AlgoConvConv` up to `bundled_conv_conv`; the cases of J, which compare its parameters and last argument by conversion, and of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvConvAlgo.v` | adapted | `MLTTSigmaId/Algorithmic/ConvConvAlgo.v`, from the same section, its corollary `algo_conv_conv`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvSymmetry.v` | adapted | `MLTTSigmaId/Algorithmic/ConvSymmetry.v`, from LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d`, its section `Symmetry`; the cases of J, which compare its parameters and last argument by conversion, and of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvTransitivity.v` | adapted | `MLTTSigmaId/Algorithmic/ConvTransitivity.v`, from the same file, its section `Transitivity`; the cases of J and `tIdElimComp` written here, and the inversions of neutral conversion widened to `tIdElimComp` |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInstances.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInstances.v`, from LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d`, its module `AlgorithmicConvProperties` up to `ConvTermAlgProperties`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvNeuInstance.v` | adapted | `MLTTSigmaId/Algorithmic/ConvNeuInstance.v`, from the same module from `ConvNeuAlgProperties`; the cases of J, which compare its parameters and last argument by conversion, and of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/IntermediateConv.v` | adapted | `MLTTSigmaId/Algorithmic/IntermediateConv.v`, from the same file, its module `IntermediateTypingProperties` up to `ConvNeuIntProperties`; the cases of J and `tIdElimComp` in neutral conversion, and the instance `TypingIdElimCompIntProperties`, written here |
| `MLTTSigmaId_WeakJ/Algorithmic/IntermediateInstance.v` | adapted | `MLTTSigmaId/Algorithmic/IntermediateInstance.v`, from the same module from `RedTermIntProperties`; the cases of J's reduction left out |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvCompleteness.v` | adapted | `MLTTSigmaId/Algorithmic/ConvCompleteness.v`, from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `Completeness`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/TypingWeakening.v` | adapted | `MLTTSigmaId/Algorithmic/TypingWeakening.v`, from LogRel-Coq `theories/Algorithmic/AlgorithmicTypingProperties.v` at `9ca549d`, its sections `TypingWk` and `AlgoTypingDet`; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/TypingShapes.v` | adapted | `MLTTSigmaId/Algorithmic/TypingShapes.v`, from the same file, its sections `SmallLarge` and `InferShape`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/AlgorithmicTyping.v` | adapted | `MLTTSigmaId/Algorithmic/AlgorithmicTyping.v`, from the same file, its module `AlgorithmicTypingProperties` up to `TypingAlgProperties`; the instance `TypingIdElimCompAlgProperties`, for `tIdElimComp`, written here |
| `MLTTSigmaId_WeakJ/Algorithmic/AlgorithmicInstance.v` | adapted | `MLTTSigmaId/Algorithmic/AlgorithmicInstance.v`, from the same module from `RedTermAlgProperties`; the cases of J's reduction left out |
| `MLTTSigmaId_WeakJ/Algorithmic/TypingCompleteness.v` | written | `MLTTSigmaId/Algorithmic/TypingCompleteness.v`, following LogRel-Coq `theories/Decidability.v` at `9ca549d`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/DeepNormalisation.v` | adapted | `MLTTSigmaId/Algorithmic/DeepNormalisation.v`, from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Checker/DecisionBasics.v` | written | `MLTTSigmaId/Checker/DecisionBasics.v`, following LogRel-Coq `theories/Checkers/Termination.v` at `9ca549d`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Checker/ConvDecision.v` | written | `MLTTSigmaId/Checker/ConvDecision.v`, following LogRel-Coq `theories/Checkers/Functions.v` and `theories/Checkers/Termination.v` at `9ca549d`; the case of J, comparing all six arguments, and that of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Checker/ConvDecisionClosed.v` | written | `MLTTSigmaId/Checker/ConvDecisionClosed.v`, following LogRel-Coq `theories/Decidability.v` at `9ca549d`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Checker/TypingDecision.v` | written | `MLTTSigmaId/Checker/TypingDecision.v`, following LogRel-Coq `theories/Checkers/Functions.v` and `theories/Checkers/Termination.v` at `9ca549d`; the case of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Checker/Decidability.v` | written | `MLTTSigmaId/Checker/Decidability.v`, following LogRel-Coq `theories/Decidability.v` at `9ca549d`; unchanged but for its imports |

## MLTTSigmaId_WeakJ_to_MLTTSigmaId

The translation of D2-W into D2, written here, by which D2-W's
consistency follows from D2's (owner decision of 2026-10-19). It sends
`tIdElimComp A x P hr` to `tRefl P[tRefl A x .: x..] hr` and every
other constructor to its namesake.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTSigmaId_WeakJ_to_MLTTSigmaId/Syntax.v` | written | — |
| `MLTTSigmaId_WeakJ_to_MLTTSigmaId/Typing.v` | written | — |
| `MLTTSigmaId_WeakJ_to_MLTTSigmaId/Consistency.v` | written | — |

## Audit

| File | Kind | Follows |
| --- | --- | --- |
| `audit/Assumptions.v` | written | — |
| `audit/Dependent.v` | written | — |
| `audit/DependentDec.v` | written | — |
