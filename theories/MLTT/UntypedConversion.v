(** Untyped algorithmic conversion of the MLTT core: conversion of
    terms and types alike, by reduction to weak-head normal form and
    comparison of heads, with η for functions by expanding the side
    that is not an abstraction, and its induction principle.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/AlgorithmicJudgments.v at commit 9ca549d, its section
    Untyped conversion and the scheme UAlgoConvInduction, without the
    rules for Σ types and identity types, and the theorem algo_uconv_wh
    of theories/Algorithmic/UntypedConvSoundness.v; the examples are
    written here.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.Notations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import Notations.

(** ** Untyped conversion *)

(** Conversion of types and terms: there is no distinction here. *)
Inductive UConvAlg : term -> term -> Type :=
  | termUConvRed {t t' u u'} :
    [t ⤳* t'] ->
    [u ⤳* u'] ->
    [t' ≅h u'] ->
    [t ≅ u]
(** Conversion of types and terms in weak-head normal form. *)
with UConvRedAlg : term -> term -> Type :=
  | UnivReflUAlg :
    [U ≅h U]
  | PiCongUAlg {A B A' B'} :
    [A ≅ A'] ->
    [B ≅ B'] ->
    [tProd A B ≅h tProd A' B']
  | NatReflUAlg :
    [tNat ≅h tNat]
  | ZeroReflUAlg :
    [tZero ≅h tZero]
  | SuccCongUAlg {t t'} :
    [t ≅ t'] ->
    [tSucc t ≅h tSucc t']
  | EmptyReflUAlg :
    [tEmpty ≅h tEmpty]
  | LamCongUAlg {A t A' t'} :
    [t ≅ t'] ->
    [tLambda A t ≅h tLambda A' t']
  | LamNeUAlg {A t n'} :
    whne n' ->
    [t ≅ eta_expand n'] ->
    [tLambda A t ≅h n']
  | NeLamUAlg {n A' t'} :
    whne n ->
    [eta_expand n ≅ t'] ->
    [n ≅h tLambda A' t']
  | NeuConvUAlg {m n} :
    [m ~ n] ->
    [m ≅h n]
(** Conversion of neutrals. *)
with UConvNeuAlg : term -> term -> Type :=
  | VarConvUAlg {n} :
    [tRel n ~ tRel n]
  | AppCongUAlg {m n t u} :
    [m ~ n] ->
    [t ≅ u] ->
    [tApp m t ~ tApp n u]
  | NatElimCongUAlg {n n' P P' hz hz' hs hs'} :
    [n ~ n'] ->
    [P ≅ P'] ->
    [hz ≅ hz'] ->
    [hs ≅ hs'] ->
    [tNatElim P hz hs n ~ tNatElim P' hz' hs' n']
  | EmptyElimCongUAlg {P P' e e'} :
    [e ~ e'] ->
    [P ≅ P'] ->
    [tEmptyElim P e ~ tEmptyElim P' e']

where "[ A ≅ B ]" := (UConvAlg A B)
and "[ A ≅h B ]" := (UConvRedAlg A B)
and "[ m ~ n ]" := (UConvNeuAlg m n).

(** ** Examples *)

(** A β-redex is convertible to its reduct. *)
Example uconv_beta : [tApp (tLambda tNat (tRel 0)) tZero ≅ tZero].
Proof.
  econstructor.
  - econstructor ; [constructor|reflexivity].
  - reflexivity.
  - constructor.
Qed.

(** A variable of function type is convertible to its η-expansion,
    though the annotations of the abstraction are not compared. *)
Example uconv_eta : [tLambda tNat (tApp (tRel 1) (tRel 0)) ≅ tRel 0].
Proof.
  econstructor ; [reflexivity|reflexivity|].
  constructor ; [constructor|].
  econstructor ; [reflexivity|reflexivity|].
  do 2 constructor.
  - constructor.
  - econstructor ; [reflexivity|reflexivity|].
    do 2 constructor.
Qed.

(** ** Induction principle *)

Scheme
  Minimality for UConvAlg Sort Type with
  Minimality for UConvRedAlg Sort Type with
  Minimality for UConvNeuAlg Sort Type.

Combined Scheme UAlgoConvInduction from
  UConvAlg_rect_nodep,
  UConvRedAlg_rect_nodep,
  UConvNeuAlg_rect_nodep.

Arguments UAlgoConvInduction PEq PRedEq PNeEq : rename.

Definition UAlgoConvInductionConcl :=
  ltac:(
    let t := type of UAlgoConvInduction in
    let t' := remove_steps t in
    exact t').

(** ** Relation to weak-head normal forms *)

Section UAlgoConvWh.

  Let PEq (A B : term) := True.
  Let PNeEq (m n : term) :=
    whne m × whne n.
  Let PRedEq (t u : term) :=
    whnf t × whnf u.

  Theorem algo_uconv_wh :
    UAlgoConvInductionConcl PEq PRedEq PNeEq.
  Proof.
    subst PEq PRedEq PNeEq ; cbn.
    apply UAlgoConvInduction.
    all: intros ; prod_splitter ; prod_hyp_splitter.
    all: now constructor.
  Qed.

End UAlgoConvWh.
