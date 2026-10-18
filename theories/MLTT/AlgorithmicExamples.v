(** Examples of each algorithmic judgment of the MLTT core: conversion
    of types, of neutrals and of terms, with and without weak-head
    normal forms, and well-formedness, inference and checking, with the
    typed algorithmic conversion.

    Source: Written here, following the algorithmic rules of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTT.AlgorithmicJudgments.

    System: MLTT. Layer: algorithms.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.AlgorithmicJudgments, MLTT.AlgorithmicInstances.

    License: MIT. *)

From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll AlgorithmicJudgments
  AlgorithmicInstances.
Import AlgorithmicTypingData AlgorithmicTypedConvData.

(** * Conversion *)

Example conv_ty_nat : [ ε |-[ al ] tNat ≅ tNat ].
Proof. repeat econstructor. Qed.

Example conv_ty_red_arr : [ ε |-[ al ] tProd tNat tNat ≅h tProd tNat tNat ].
Proof. repeat econstructor. Qed.

(** A variable is convertible to itself at its type in the context. *)
Example conv_neu_var : [ ε ,, tNat |-[ al ] tRel 0 ~ tRel 0 ▹ tNat ].
Proof. repeat econstructor. Qed.

Example conv_neu_red_var : [ ε ,, tNat |-[ al ] tRel 0 ~h tRel 0 ▹ tNat ].
Proof. repeat econstructor. Qed.

(** β: both sides are reduced to weak-head normal form first. *)
Example conv_tm_beta :
  [ ε |-[ al ] tApp (tLambda tNat (tRel 0)) tZero ≅ tZero : tNat ].
Proof.
  eapply termConvRed.
  - reflexivity.
  - eapply redSuccAlg; [now constructor|reflexivity].
  - reflexivity.
  - constructor.
Qed.

(** η: functions are compared by applying them to a fresh variable. *)
Example conv_tm_red_eta :
  [ ε |-[ al ] tLambda tNat (tRel 0) ≅h tLambda tNat (tRel 0) : tProd tNat tNat ].
Proof.
  apply termFunConvAlg; [constructor|constructor|].
  cbn; eapply termConvRed.
  - reflexivity.
  - eapply redSuccAlg; [now constructor|reflexivity].
  - eapply redSuccAlg; [now constructor|reflexivity].
  - cbn; eapply termNeuConvAlg; repeat econstructor.
Qed.

(** * Typing *)

Example wf_ctx_nat : [ |-[ al ] ε ,, tNat ].
Proof. repeat econstructor. Qed.

Example wf_ty_arr : [ ε |-[ al ] tProd tNat tNat ].
Proof. repeat econstructor. Qed.

(** The identity function on natural numbers infers its type. *)
Example inf_id_nat : [ ε |-[ al ] tLambda tNat (tRel 0) ▹ tProd tNat tNat ].
Proof. repeat econstructor. Qed.

Example inf_red_var : [ ε ,, tNat |-[ al ] tRel 0 ▹h tNat ].
Proof. repeat econstructor. Qed.

(** An application checks against the type its function's codomain
    gives it, up to conversion. *)
Example check_app : [ ε |-[ al ] tApp (tLambda tNat (tRel 0)) tZero ◃ tNat ].
Proof.
  eapply checkConv.
  - eapply (infApp (A := tNat) (B := tNat)).
    + repeat econstructor.
    + eapply checkConv; repeat econstructor.
  - repeat econstructor.
Qed.
