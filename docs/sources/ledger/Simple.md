# Source ledger: systems of map sections 1 to 5 and their libraries

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## STLC

Simply typed λ-calculus with booleans. All files written here on
2026-10-18, following the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `STLC/Syntax.v` | written | Pierce, TAPL ch. 6 (indices), 8–9; de Bruijn 1972; σ-calculus of Abadi, Cardelli, Curien and Lévy (JFP 1991, authors' version, §3.1, pp. 10–11) |
| `STLC/Typing.v` | written | Pierce, TAPL fig. 3-1, 8-1, 9-1 |
| `STLC/Substitution.v` | written | The usual stability order, as in MetaRocq's PCUIC (Sozeau et al., JACM 2025, accepted version, §5.2) |
| `STLC/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `STLC/Determinism.v` | written | Software Foundations vol. 2, v7.1 (2026-08-24), Norm: step_deterministic (§Determinism), value__normal (§Reduction), step_preserves_halting (§Normalization), multistep_App2; Smallstep: multistep_congr_1 (§Normal Forms Again) |
| `STLC/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18 |
| `STLC/Normalization.v` | written | Tait 1967 (from memory), arranged as in Software Foundations vol. 2, v7.1 (2026-08-24), Norm: §The N relation, §Membership in N_T Is Invariant Under Reduction, §Completed Proof using N, with parallel substitution of related closed terms |
| `STLC/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `STLC/Checker.v` | written | Pierce, TAPL ch. 10; bidirectional reading of Pierce and Turner, TOPLAS 2000 |

## SystemT

Gödel's System T with products and sums. All files written here on
2026-10-18, following the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `SystemT/Syntax.v` | written | Gödel 1958; Harper, PFPL 2nd ed. (abbreviated online edition), ch. 9–11, without unit and void, the recursor's step a term, injections with one summand's type; de Bruijn 1972; σ-calculus of Abadi, Cardelli, Curien and Lévy |
| `SystemT/Typing.v` | written | Harper, PFPL 2nd ed. (abbreviated online edition), rules (9.1)–(9.3), (10.1)–(10.2), (11.1)–(11.2), eager; the recursor's step a term applied to the recursive call, evaluated first, against (9.3g) |
| `SystemT/Substitution.v` | written | The usual stability order, as in `STLC/Substitution.v` |
| `SystemT/Safety.v` | written | Harper, PFPL 2nd ed. (abbreviated online edition), Theorems 9.3, 10.1 and 11.1; preservation in any context; Wright and Felleisen 1994 |
| `SystemT/Determinism.v` | written | Software Foundations vol. 2, v7.1 (2026-08-24), Norm: step_deterministic (§Determinism), value__normal (§Reduction), step_preserves_halting (§Normalization), as in `STLC/Determinism.v` |
| `SystemT/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18, stated for pointwise-equal composites |
| `SystemT/Reducibility.v` | written | Tait 1967 (from memory), arranged as in Software Foundations vol. 2, v7.1 (2026-08-24), Norm: §The N relation, §Membership in N_T Is Invariant Under Reduction; split from `SystemT/Normalization.v` on 2026-11-13 |
| `SystemT/Normalization.v` | written | Tait 1967 (from memory), arranged as in Software Foundations vol. 2, v7.1 (2026-08-24), Norm: §Completed Proof using N, with parallel substitution of related closed terms |
| `SystemT/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `SystemT/Checker.v` | written | Pierce, TAPL ch. 10; bidirectional reading of Pierce and Turner, TOPLAS 2000 |

## STLC_Intrinsic

The intrinsically typed variant of STLC. All files written here on
2026-10-18, following the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `STLC_Intrinsic/Syntax.v` | written | Pierce, TAPL ch. 8–9 [1] |
| `STLC_Intrinsic/Safety.v` | written | Pierce, TAPL fig. 8-1, 9-1 and thm. 9.3.5; preservation by construction as in Altenkirch and Reus, CSL 1999 |
| `STLC_Intrinsic/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18, stated for pointwise-equal composites |
| `STLC_Intrinsic/Determinism.v` | written | Software Foundations vol. 2, v7.1 (2026-08-24), Norm: step_deterministic (§Determinism), value__normal (§Reduction), step_preserves_halting (§Normalization), multistep_App2; Smallstep: multistep_congr_1 (§Normal Forms Again); Hedberg 1998 for the dependent-pair equalities |
| `STLC_Intrinsic/Normalization.v` | written | Tait 1967 (from memory), arranged as in Software Foundations vol. 2, v7.1 (2026-08-24), Norm: §The N relation, §Membership in N_T Is Invariant Under Reduction, §Completed Proof using N, with parallel substitution of related closed terms |
| `STLC_Intrinsic/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `STLC_Intrinsic/Checker.v` | written | Pierce, TAPL ch. 10; elaboration into typed terms as in Altenkirch and Reus, CSL 1999 |

Notes, continuing the Follows cell of the row marked with their number:

1. `STLC_Intrinsic/Syntax.v`: Altenkirch and Reus, CSL 1999; Benton, Hur, Kennedy and McBride, JAR 2012; σ-calculus of Abadi, Cardelli, Curien and Lévy (JFP 1991, authors' version, §3.1, pp. 10–11)

## STLC_Scoped

The scope-indexed variant of STLC, for the binder representation
experiment. All files written here on 2026-10-18, following the works
listed; no code adapted. Since 2026-10-19 it extends STLC, whose
syntax, typing, substitution and safety files it imports, and its
copies of those files are gone.

| File | Kind | Follows |
| --- | --- | --- |
| `STLC_Scoped/Syntax.v` | written | Pierce, TAPL ch. 8–9 [1] |
| `STLC_Scoped/Typing.v` | written | Pierce, TAPL fig. 3-1, 8-1, 9-1, with contexts as functions on the scope |
| `STLC_Scoped/Substitution.v` | written | The usual stability order, as in `STLC/Substitution.v` |
| `STLC_Scoped/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `STLC_Scoped/Determinism.v` | written | Software Foundations vol. 2, v7.1 (2026-08-24), Norm: step_deterministic (§Determinism), value__normal (§Reduction), step_preserves_halting (§Normalization), multistep_App2; Smallstep: multistep_congr_1 (§Normal Forms Again) |
| `STLC_Scoped/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18, as in `STLC/Sigma.v` |
| `STLC_Scoped/Normalization.v` | written | Tait 1967 (from memory), arranged as in Software Foundations vol. 2, v7.1 (2026-08-24), Norm: §The N relation, §Membership in N_T Is Invariant Under Reduction, §Completed Proof using N, with parallel substitution of related closed terms |
| `STLC_Scoped/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization) |
| `STLC_Scoped/Checker.v` | written | Pierce, TAPL ch. 10; Pierce and Turner, TOPLAS 2000 |

Notes, continuing the Follows cell of the row marked with their number:

1. `STLC_Scoped/Syntax.v`: well-scoped de Bruijn terms of Bird and Paterson, JFP 1999, and Altenkirch and Reus, CSL 1999; σ-calculus of Abadi, Cardelli, Curien and Lévy (JFP 1991, authors' version, §3.1, pp. 10–11)

## STLC_NbE

The variant of STLC whose normalization is to be proved by
normalization by evaluation, for the normalization technique
experiment. All files written here on 2026-10-18, following the works
listed; no code adapted. Since 2026-10-19 it extends STLC, whose
syntax, typing, substitution and safety files it imports, and its
copies of those files are gone.

| File | Kind | Follows |
| --- | --- | --- |
| `STLC_NbE/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18, as in `STLC/Sigma.v` [1] |
| `STLC_NbE/Conversion.v` | written | Typed βη-equality after Abel, habilitation thesis, 2013, §2.2, Fig. 2.2, there for System T with a rule of reflexivity, here with booleans and reflexivity derived; Harper and Pfenning, TOCL 2005 (authors' version), §2.5, define LF's by parallel conversion and extensionality instead |
| `STLC_NbE/ConvStability.v` | written | The usual stability order, as in `STLC/Substitution.v` |
| `STLC_NbE/Normal.v` | written | Normal and neutral forms after Berger and Schwichtenberg, LICS 1991, and Abel, habilitation thesis, 2013, ch. 2, Fig. 2.3, there for System T, here with booleans and a conditional |
| `STLC_NbE/Semantics.v` | written | Reflection and reification after Berger and Schwichtenberg, LICS 1991 (authors' version), §1, their mse and p→e [2] |
| `STLC_NbE/LogicalRelation.v` | written | Glueing relation of Altenkirch [3] |
| `STLC_NbE/Normalization.v` | written | Berger and Schwichtenberg, LICS 1991; soundness as in Abel, habilitation thesis, 2013, §2.6, there for System T over context extensions, here for booleans over renamings |
| `STLC_NbE/Canonicity.v` | written | Canonicity from normal forms, as in Abel, habilitation thesis, 2013; canonical forms of Pierce, TAPL lemma 9.3.4 |
| `STLC_NbE/Checker.v` | written | As `STLC/Checker.v`: Pierce, TAPL ch. 10; Pierce and Turner, TOPLAS 2000; synthesis returns a derivation |

Notes, continuing the Follows cell of the row marked with their number:

1. `STLC_NbE/Sigma.v`: the equations past `subst1` and `ren S` that STLC lacks
2. `STLC_NbE/Semantics.v`: Kripke function space after Altenkirch, Hofmann and Streicher, CTCS 1995 (authors' version), §2.2, Definition 2, there presheaves over weakenings with one base type, here over renamings with booleans; a conditional on a neutral reflected as Abel, habilitation thesis, 2013, §2.3, reflects primitive recursion on a neutral natural number
3. `STLC_NbE/LogicalRelation.v`: Hofmann and Streicher, CTCS 1995, in the syntactic form of Abel, habilitation thesis, 2013, §2.6, there for System T over context extensions with liftable neutrals, here for booleans over renamings

## SystemF

Church-style System F. All files written here on 2026-10-18, following
the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `SystemF/Syntax.v` | written | Girard 1972; Reynolds 1974 [1] |
| `SystemF/TypeSigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18 for types, stated for pointwise-equal composites |
| `SystemF/Typing.v` | written | Pierce, TAPL fig. 23-1, with shifted contexts for de Bruijn type variables |
| `SystemF/Substitution.v` | written | Type substitution, then term renaming and substitution, as in `SystemT/Substitution.v` |
| `SystemF/Safety.v` | written | Pierce, TAPL sec. 23.5; Wright and Felleisen 1994 |
| `SystemF/TermSigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18 for terms with two sorts of variable |
| `SystemF/LogicalRelation.v` | written | Girard 1972; Girard, Lafont and Taylor, Proofs and Types, ch. 14, in a call-by-value form whose candidates need no (CR 1–3) |
| `SystemF/Normalization.v` | written | Girard 1972; Girard, Lafont and Taylor, Proofs and Types, ch. 14, whose strong normalisation is here weak, under call-by-value |
| `SystemF/Consistency.v` | written | Reynolds, IFIP 1983 (parametricity); Girard, Lafont and Taylor, Proofs and Types, ch. 14, for the quantification over candidates only, theirs never being empty |
| `SystemF/Checker.v` | written | Pierce, TAPL ch. 10 and 23 |

Notes, continuing the Follows cell of the row marked with their number:

1. `SystemF/Syntax.v`: Pierce, TAPL ch. 23; de Bruijn 1972 for both sorts, as in the POPLmark challenge; σ-calculus of Abadi, Cardelli, Curien and Lévy (JFP 1991, authors' version, §3.1, pp. 10–11)

## Linear

The multiplicative linear λ-calculus. All files written here on
2026-10-18, following the works listed.

| File | Kind | Follows |
| --- | --- | --- |
| `Linear/Syntax.v` | written | Girard 1987; Abramsky 1993; Walker, ATTAPL ch. 1; de Bruijn 1972; σ-calculus of Abadi, Cardelli, Curien and Lévy (JFP 1991, authors' version, §3.1, pp. 10–11) |
| `Linear/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18, as in `SystemT/Sigma.v` |
| `Linear/Typing.v` | written | Walker, ATTAPL ch. 1 (context splitting), multiplicative fragment |
| `Linear/Contexts.v` | written | Walker, ATTAPL ch. 1; insertion at an index written here |
| `Linear/Substitution.v` | written | Walker, ATTAPL ch. 1 (substitution lemma), at a de Bruijn index |
| `Linear/Safety.v` | written | Walker, ATTAPL ch. 1; Wright and Felleisen 1994 |
| `Linear/Bound.v` | written | Walker, ATTAPL ch. 1 (exact usage); Girard 1987 (multiplicative cut elimination shrinks proofs) |
| `Linear/Normalization.v` | written | Girard 1987, §II.3, p. 5 (proofs diminish in size without structural rules), by the size decrease of `Linear/Bound.v` |
| `Linear/Checker.v` | written | Hodas and Miller 1994 (input/output contexts); Walker, ATTAPL ch. 1 |

## Graded

The graded λ-calculus over a semiring of grades. All files written here
on 2026-10-18, following the works listed; `graded-type-theory` is
followed, not adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Graded/Semiring.v` | written | None-one-tons of McBride, LNCS 9600, 2016 (author's copy), Definition 2, p. 3; Atkey, LICS 2018 (author's copy), §2.1.1, p. 2 [1] |
| `Graded/Syntax.v` | written | Graded arrow of Atkey, LICS 2018 (author's copy), §2.1.2, p. 3; promotion and let of GrMini, Orchard, Liepelt and Eades, PACMPL 3 (ICFP 2019), art. 110, §3, p. 110:7, with the grade on the terms [2] |
| `Graded/Typing.v` | written | GrMini's rules abs, app, pr and let with the grades out of the contexts, Orchard, Liepelt and Eades, PACMPL 3 (ICFP 2019), art. 110, §3, p. 110:8; typing apart from usage as in `graded-type-theory` (Abel, Danielsson and Eriksson, PACMPL 7 (ICFP 2023), art. 220), §2.1, p. 220:4; Pierce, TAPL ch. 9 |
| `Graded/Usage.v` | written | The grade assignment of `graded-type-theory` (Abel, Danielsson and Eriksson, PACMPL 7 (ICFP 2023), art. 220), Fig. 4, p. 220:13; box rules after GrMini's pr and let, Orchard, Liepelt and Eades, PACMPL 3 (ICFP 2019), art. 110, §3, Definitions 3.1 and 3.2, p. 110:8; vectors for the contexts of Atkey, LICS 2018 (author's copy), §2.1, p. 2, which has no subsumption (§2.3, p. 5) |
| `Graded/Substitution.v` | written | The usual stability order, as in `SystemT/Substitution.v` |
| `Graded/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `Graded/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; derived laws, §3.2, pp. 17–18, as in `SystemT/Sigma.v` |
| `Graded/Determinism.v` | written | Software Foundations vol. 2, v7.1 (2026-08-24), Norm: step_deterministic (§Determinism), value__normal (§Reduction), step_preserves_halting (§Normalization) |
| `Graded/Normalization.v` | written | Tait 1967 (from memory), arranged as in Software Foundations vol. 2, v7.1 (2026-08-24), Norm: §The N relation, §Membership in N_T Is Invariant Under Reduction, §Completed Proof using N, with parallel substitution of related closed terms |
| `Graded/UsageSubst.v` | written | Lemmas 2.4 and 2.5 of Atkey, LICS 2018 (author's copy), p. 5, without its side condition on the judgements' grades; Theorem 5.3 of `graded-type-theory` (Abel, Danielsson and Eriksson, PACMPL 7 (ICFP 2023), art. 220), p. 220:16, for one variable [3] |
| `Graded/Bound.v` | written | Theorem 5.4 of `graded-type-theory` (Abel, Danielsson and Eriksson, PACMPL 7 (ICFP 2023), art. 220), p. 220:16, over call-by-value step sequences rather than one typed weak head step; Lemma 2.5 of Atkey, LICS 2018 (author's copy), p. 5 |
| `Graded/UsageInference.v` | written | Definition B.1 and Theorem B.2 of `graded-type-theory` (Abel, Danielsson and Eriksson, PACMPL 7 (ICFP 2023), art. 220), p. 220:33, with checks at binders for the theorem's premise |
| `Graded/Checker.v` | written | The checker of `STLC/Checker.v`, with the usage inference of `Graded/UsageInference.v`; Theorem B.3 of `graded-type-theory` (Abel, Danielsson and Eriksson, PACMPL 7 (ICFP 2023), art. 220), p. 220:34 |

Notes, continuing the Follows cell of the row marked with their number:

1. `Graded/Semiring.v`: exact usage of Orchard, Liepelt and Eades, PACMPL 3 (ICFP 2019), art. 110, Definition 4.1, p. 110:11; the linear and affine orders written here; the record and vectors it exports are in `LibGrades/Grades.v`
2. `Graded/Syntax.v`: grades on abstraction and application as in `graded-type-theory`, Fig. 4, p. 220:13; σ-calculus of Abadi, Cardelli, Curien and Lévy (JFP 1991, authors' version, §3.1, pp. 10–11)
3. `Graded/UsageSubst.v`: at an index as in `Linear/Substitution.v`

## Fuzz

The terminating core of Fuzz, the sensitivity calculus. All files
written here on 2026-10-18, following the paper; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Fuzz/Grade.v` | written | Sensitivities of Reed and Pierce, ICFP 2010 (author's copy), pp. 4–5 and 11, over the standard library's canonical rationals `Qc`, zero included where the paper's annotations are positive |
| `Fuzz/Syntax.v` | written | Reed and Pierce, ICFP 2010 (author's copy), Fig. 1, p. 5, and §2.4, p. 4 (core without type variables, recursive types, unit, sums, `&` or `→`; numbers, constants and addition built in); σ-calculus as in `Graded/Syntax.v` |
| `Fuzz/Typing.v` | written | Reed and Pierce, ICFP 2010 (author's copy), Fig. 2, p. 5; typing apart from sensitivity as in `Graded/Typing.v`; small-step, after Pierce, TAPL ch. 9, against the paper's big-step Fig. 3 |
| `Fuzz/Sensitivity.v` | written | Sensitivity annotations of Reed and Pierce, ICFP 2010 (author's copy), Fig. 2, p. 5, with ⊗E and !E at the factor 1, as a judgment over vectors as in `Graded/Usage.v` [1] |
| `Fuzz/Substitution.v` | written | The usual stability order, as in `Graded/Substitution.v` |
| `Fuzz/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994 |
| `Fuzz/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; derived laws, §3.2, pp. 17–18, as in `Graded/Sigma.v` |
| `Fuzz/Determinism.v` | written | Software Foundations vol. 2, v7.1 (2026-08-24), Norm: step_deterministic (§Determinism), value__normal (§Reduction), step_preserves_halting (§Normalization) |
| `Fuzz/Normalization.v` | written | Tait 1967 (from memory), arranged as in Software Foundations vol. 2, v7.1 (2026-08-24), Norm: §The N relation, §Membership in N_T Is Invariant Under Reduction, §Completed Proof using N, with parallel substitution of related closed terms |
| `Fuzz/Metric.v` | written | The metric on numbers (§2.1, p. 2) and the dot product of Theorem 6.4 (p. 11) of Reed and Pierce, ICFP 2010 (author's copy); `dot_var1`, `mul_inf` and `add_shuffle` written here on 2026-10-20 for NumFuzz's error soundness |
| `Fuzz/Relation.v` | written | The step-indexed metric logical relation of Reed and Pierce, ICFP 2010 (author's copy), Fig. 7, p. 14, without step indices; not their metric of Fig. 5 |
| `Fuzz/Bound.v` | written | The metric preservation theorem of Reed and Pierce, ICFP 2010 (author's copy), Theorem 6.4, p. 11, as their Lemma A.2, p. 13, without step indices |
| `Fuzz/SensInference.v` | written | Definition B.1 and Theorem B.2 of `graded-type-theory` (Abel, Danielsson and Eriksson, PACMPL 7 (ICFP 2023), art. 220), p. 220:33, as in `Graded/UsageInference.v` |
| `Fuzz/Checker.v` | written | The checker of `Graded/Checker.v` |

Notes, continuing the Follows cell of the row marked with their number:

1. `Fuzz/Sensitivity.v`: sensitivities as an instance of `LibGrades/Grades.v`, whose vectors it uses

## NumFuzz

The sensitivity calculus for rounding error of Kellison and Hsu,
arXiv 2405.04612v2. All files written here on 2026-10-20, following
the paper; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `NumFuzz/Syntax.v` | written | Kellison and Hsu, arXiv 2405.04612v2, §3.1, Fig. 1, p. 7, with the annotations of Fig. 10, p. 26; σ-calculus as in `Fuzz/Syntax.v`; the decider of values written here on 2026-10-21 |
| `NumFuzz/Typing.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Fig. 2, p. 8, Fig. 3, p. 10, and Definition 4.16, p. 21, with sequences typed as in Lemma 4.15, p. 20, and without the reassociation step; sensitivity vectors as in `Fuzz/Sensitivity.v` |
| `NumFuzz/Examples.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Fig. 2, p. 8, Fig. 3, p. 10, and Definition 4.16, p. 21; moved out of `NumFuzz/Typing.v` on 2026-10-20 |
| `NumFuzz/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; Id and derived laws, §3.2, pp. 17–18, as in `Fuzz/Sigma.v` |
| `NumFuzz/Weakening.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Lemma 3.3, p. 9, at a de Bruijn index; vectors as in `Graded/UsageSubst.v` |
| `NumFuzz/Substitution.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Lemma 3.4, p. 10, for open values; the substitution lemma for usage of Atkey, LICS 2018, as in `Graded/UsageSubst.v` |
| `NumFuzz/Inversion.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Fig. 2, p. 8, and the subsumption step of Lemma 4.15's monadic cases, p. 20, by Lemma 4.13, p. 19 |
| `NumFuzz/Safety.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Lemmas 4.15, p. 20, and 4.18, p. 21, for open terms and without their equality of semantics; determinism as stated after Definition 4.16, p. 21 |
| `NumFuzz/Reducibility.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Definition 3.6, p. 10, and Fig. 4, p. 11, without the depth index, since a rounding steps |
| `NumFuzz/Normalization.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Theorem 3.5, p. 10, and Lemma 3.9, p. 11; Tait, JSL 1967 (from memory), as in `Fuzz/Normalization.v` |
| `NumFuzz/Relation.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Definitions 4.1, p. 12, 4.3, p. 14, 4.8, p. 16, and 4.16, p. 21, as a binary relation between the ideal and floating-point runs; the logical relation of `Fuzz/Relation.v` (Reed and Pierce, ICFP 2010, Fig. 7, p. 14, without step indices) |
| `NumFuzz/RelatedTerms.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Definition 4.16, p. 21, and the proof of Corollary 4.20, p. 22; related terms and substitutions as in `Fuzz/Relation.v` |
| `NumFuzz/Fundamental.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Definition 4.11, p. 17, and §4.3, pp. 16-20, by the relation of `NumFuzz/Relation.v` in place of the metric semantics; as `Fuzz/Bound.v` |
| `NumFuzz/Bound.v` | written | Kellison and Hsu, arXiv 2405.04612v2, Corollary 4.20, p. 22, from the fundamental lemma in place of Lemmas 4.18 and 4.19, pp. 21-22 |
| `NumFuzz/Bounds.v` | written | strict and attained lower bounds on sensitivities, for the strict bounds of the owner decision of 2026-10-21, extending the least sensitivities of Kellison and Hsu, arXiv 2405.04612v2, §6.1, Fig. 10, p. 26 |
| `NumFuzz/ScaledBounds.v` | written | products and scales of the bounds of `NumFuzz/Bounds.v`, the common scale and finite choice, written here on 2026-10-21 |
| `NumFuzz/Annotated.v` | written | Kellison and Hsu, arXiv 2405.04612v2, the annotations of §6.1, Fig. 10, p. 26, extended to injections and to the variables eliminators bind by the owner decision of 2026-10-21; typing rules as in `NumFuzz/Typing.v` |
| `NumFuzz/BoundedTypes.v` | written | types whose monad grades are the bounds of `NumFuzz/Bounds.v`, their shapes and meets, for the checker of `NumFuzz/Checker.v`, written here on 2026-10-21 |
| `NumFuzz/BoundVectors.v` | written | vectors of the bounds of `NumFuzz/Bounds.v` and their splitting at one scale, for the checker of `NumFuzz/Checker.v`, written here on 2026-10-21 |
| `NumFuzz/Checker.v` | written | Kellison and Hsu, arXiv 2405.04612v2, the bottom-up algorithm of §6.1, Fig. 10, p. 26, here returning bounds for the annotated typing of `NumFuzz/Annotated.v`, as the owner decided on 2026-10-21 |
| `NumFuzz/CheckerSound.v` | written | Kellison and Hsu, arXiv 2405.04612v2, algorithmic soundness, Theorem 6.3, p. 27, for the checker of `NumFuzz/Checker.v` |
| `NumFuzz/BoundedTypesComplete.v` | written | completeness of the shapes and meets of `NumFuzz/BoundedTypes.v`, and closure under `T_sub`, for the checker of `NumFuzz/Checker.v`, written here on 2026-10-21 |
| `NumFuzz/CheckerComplete.v` | written | completeness of the checker of `NumFuzz/Checker.v` and the decision of the annotated typing, written here on 2026-10-21; the paper (arXiv 2405.04612v2, Theorem 6.3, p. 27) proves only soundness |

## Cost

The λ-calculus with a cost monad and step counting. All files written
here on 2026-10-18, following the papers; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Cost/Syntax.v` | written | Moggi, I&C 1991; the annotated monad of Danielsson, POPL 2008 [1] |
| `Cost/Typing.v` | written | Moggi, I&C 1991, Table 9 (no equations); Danielsson, POPL 2008, §3 and §6 (annotations bound ticks, may be weakened, here at no cost where §6's `wait` adds one); Pierce, TAPL ch. 9 |
| `Cost/Substitution.v` | written | The usual stability order, as in `STLC/Substitution.v` |
| `Cost/Safety.v` | written | Pierce, TAPL thm. 9.3.5 and 9.3.9; Wright and Felleisen 1994; Danielsson, POPL 2008, §3 and §9.3, for one step counting ticks, call-by-value, with no heap credit |
| `Cost/Bound.v` | written | Soundness of the time annotations of Danielsson, POPL 2008, §9.3, restated: ticks for reductions, call-by-value for call-by-need, no amortisation over heap credit, the outer grade for the sum of nested ones |
| `Cost/Sigma.v` | written | σ-calculus laws of Abadi, Cardelli, Curien and Lévy, JFP 1991 (authors' version): Clos, §3.1, p. 11; laws derived with §3.2's rules, pp. 17–18, as in `Fuzz/Sigma.v` |
| `Cost/Determinism.v` | written | Software Foundations vol. 2, v7.1 (2026-08-24), Norm: step_deterministic (§Determinism), value__normal (§Reduction), step_preserves_halting (§Normalization); execution lemmas written here |
| `Cost/Normalization.v` | written | Tait 1967 (from memory), arranged as in Software Foundations vol. 2, v7.1 (2026-08-24), Norm: §The N relation, §Membership in N_T Is Invariant Under Reduction, §Completed Proof using N, with parallel substitution of related closed terms; computation types in the direct form, where Lindley and Stark, TLCA 2005, need ⊤⊤-lifting for strong normalization |
| `Cost/Canonicity.v` | written | Pierce, TAPL lemma 9.3.4 (canonical forms) and ch. 12 (normalization), as in `STLC/Canonicity.v`; added 2026-10-20 |
| `Cost/Patterns.v` | written | Patterns of types with grades exact or bounded below [2] |
| `Cost/Checker.v` | written | Pierce, TAPL ch. 10 and 16 (synthesis, minimal types, the meet of conditional branches); added 2026-10-20 |

Notes, continuing the Follows cell of the row marked with their number:

1. `Cost/Syntax.v`: graded monads after Katsumata's parametric effect monads, POPL 2014, Def. 2.2; `bind` carries the type it binds since 2026-10-20
2. `Cost/Patterns.v`: and their intersection, in the part of the meet of Pierce, TAPL ch. 16; added 2026-10-20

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
2026-10-18, following the papers; no code adapted. Versions read: Wadler,
Propositions as Sessions, JFP 24(2-3), 2014 (first at ICFP 2012), and
Caires and Pfenning, CONCUR 2010, author's version; each file's
`Source:` line gives the locators.

| File | Kind | Follows |
| --- | --- | --- |
| `Session/Syntax.v` | written | Wadler, Propositions as Sessions, ICFP 2012 (multiplicative and additive fragment); Caires and Pfenning, CONCUR 2010 |
| `Session/Typing.v` | written | The typing and cut reductions of Wadler, ICFP 2012, with contexts of endpoints split as in `Linear/Typing.v` |
| `Session/Contexts.v` | written | The splitting facts of `Linear/Contexts.v`, for contexts that are functions |
| `Session/Renaming.v` | written | Exchange for Wadler, ICFP 2012, with channels moved past absent ones; linearity of the typing |
| `Session/Safety.v` | written | Preservation by cut reduction (Wadler, ICFP 2012); session fidelity of Caires and Pfenning, CONCUR 2010 |
| `Session/Progress.v` | written | Deadlock freedom as the top-level step of cut elimination (Wadler, ICFP 2012 [1] |
| `Session/Checker.v` | written | The checker of `STLC/Checker.v`, splitting by free channels (linearity of the typing of Wadler, ICFP 2012) |
| `Session/RenamingSteps.v` | written | Renaming commutes with the cut reductions of Wadler, ICFP 2012, for well-typed processes |
| `Session/Hereditary.v` | written | A height-indexed hereditary normalization predicate for the top-level cut elimination of Wadler [2] |
| `Session/Normalization.v` | written | Top-level cut elimination (Wadler, JFP 2014, §3.7, Theorem 2) [3] |

Notes, continuing the Follows cell of the row marked with their number:

1. `Session/Progress.v`: Caires and Pfenning, CONCUR 2010); the two-valued model of classical linear logic
2. `Session/Hereditary.v`: ICFP 2012, closed under renaming
3. `Session/Normalization.v`: every well-typed process reduces to one that is not a cut, by induction on the cut type and the heights; for the fragment of `Session/Syntax.v` (no forwarding, units 0 and ⊤, exponentials or quantifiers), with `steps` in place of reduction up to the structural equivalence of §3.7

## LibSteps

The library of facts about reduction sequences that hold for any
reduction relation, shared by STLC, SystemT, STLC_Intrinsic,
STLC_Scoped, SystemF, Graded, Fuzz and Cost, and since 2026-10-20
by Session. Written here on
2026-10-19 from the eight systems' identical copies; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `LibSteps/Steps.v` | written | Software Foundations vol. 2, v7.1 (2026-08-24), Smallstep: multi_trans (§Multi-Step Reduction), multistep_congr_1 and _2 and normal_forms_unique (§Normal Forms Again); Norm: step_preserves_halting (§Normalization) [1] |

Notes, continuing the Follows cell of the row marked with their number:

1. `LibSteps/Steps.v`: transitivity of `clos_refl_trans_1n` and its closure under a function that preserves steps, moved from the systems' `Determinism.v` and `SystemF/Normalization.v`; `steps_step_value` for a deterministic relation, proved once for the `Determinism.v` of SystemT, Cost, Graded and Fuzz; `steps_value_unique` under the same hypotheses, proved once for the `Canonicity.v` of STLC, STLC_Scoped, STLC_Intrinsic and SystemT

## LibGrades

The library of preordered semirings of grades and grade vectors,
shared by Graded, Fuzz and NumFuzz. Written here on 2026-10-20, moved
from `Graded/Semiring.v`, whose vectors Fuzz had restated, and from
`Graded/UsageSubst.v`; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `LibGrades/Grades.v` | written | The rig of McBride, LNCS 9600, 2016 (author's copy), Definition 1, p. 3, and its order, §12, p. 21; Atkey, LICS 2018 (author's copy), §2.1.1, p. 2 [1] |
| `LibGrades/VectorsAt.v` | written | Atkey, LICS 2018 (author's copy), Lemma 2.5, p. 5: `ins_at`, `del_at` and the identities of `Graded/UsageSubst.v`, moved there on 2026-10-20 for NumFuzz |

Notes, continuing the Follows cell of the row marked with their number:

1. `LibGrades/Grades.v`: Orchard, Liepelt and Eades, PACMPL 3 (ICFP 2019), art. 110, §4.2, p. 110:10, total, and Graded's order the reverse of its rule ⊑ (§4.3.5, p. 110:18): the `semiring` record and the vectors of `Graded/Semiring.v`, with `vtail` and `vof` from Graded's and Fuzz's inference and checker files, and `add_zero_r` and `add_swap` from `Graded/UsageSubst.v` and `Fuzz/Metric.v`

## LibRen

The library of renamings of de Bruijn indices, shared by STLC,
SystemT, SystemF, Linear, Graded, Fuzz, Cost, AARA and Session.
Written here on 2026-10-20 from the nine systems' identical copies in
their `Syntax.v`; no code adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `LibRen/Renamings.v` | written | Abadi, Cardelli, Curien and Lévy, Explicit Substitutions, JFP 1991 (authors' version), §3.1, p. 11: the lifting of rule Abs, at renamings, and instances of Clos |
