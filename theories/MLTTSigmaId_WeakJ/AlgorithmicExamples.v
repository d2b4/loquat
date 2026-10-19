(** Examples of each algorithmic judgment of D2-W: conversion of types, of
    neutrals and of terms, with and without weak-head normal forms, and
    well-formedness, inference and checking, with the typed algorithmic
    conversion, among them the rules for Σ types and identity types, and
    those of J and tIdElimComp, which are neutral.

    Source: Written here, following the algorithmic rules of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTTSigmaId_WeakJ.AlgorithmicJudgments.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    MLTTSigmaId_WeakJ.AlgorithmicJudgments, MLTTSigmaId_WeakJ.AlgorithmicInstances.

    License: MIT. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll AlgorithmicJudgments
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

(** Σ types are compared componentwise. *)
Example conv_ty_red_sig : [ ε |-[ al ] tSig tNat tNat ≅h tSig tNat tNat ].
Proof. repeat econstructor. Qed.

(** η for pairs: pairs are compared by their projections. *)
Example conv_tm_red_pair_eta :
  [ ε |-[ al ] tPair tNat tNat tZero tZero ≅h tPair tNat tNat tZero tZero
      : tSig tNat tNat ].
Proof.
  apply termPairConvAlg; [constructor|constructor|..].
  - eapply termConvRed.
    + reflexivity.
    + eapply redSuccAlg; [now constructor|reflexivity].
    + eapply redSuccAlg; [now constructor|reflexivity].
    + constructor.
  - cbn; eapply termConvRed.
    + reflexivity.
    + eapply redSuccAlg; [now constructor|reflexivity].
    + eapply redSuccAlg; [now constructor|reflexivity].
    + constructor.
Qed.

(** The first projection of a variable of a Σ type is neutral. *)
Example conv_neu_fst :
  [ ε ,, tSig tNat tNat |-[ al ] tFst (tRel 0) ~ tFst (tRel 0) ▹ tNat ].
Proof. repeat econstructor. Qed.

(** J on [refl] does not reduce: it is a neutral, and its last argument
    is compared by conversion. *)
Example conv_neu_idelim_refl :
  [ ε |-[ al ] tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero)
    ~ tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero) ▹ tNat ].
Proof.
  eapply (neuIdElimCong (P := tNat) (y := tZero) (e := tRefl tNat tZero)).
  all: eapply termConvRed || eapply typeConvRed.
  all: try solve [repeat econstructor].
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

Example wf_ty_id : [ ε |-[ al ] tId tNat tZero tZero ].
Proof. repeat econstructor. Qed.

Example inf_refl : [ ε |-[ al ] tRefl tNat tZero ▹ tId tNat tZero tZero ].
Proof. repeat econstructor. Qed.

(** The computation term of J infers the identity type that states J's
    computation rule. *)
Example inf_idelim_comp :
  [ ε |-[ al ] tIdElimComp tNat tZero tNat tZero ▹
    tId tNat (tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero)) tZero ].
Proof.
  eapply (infIdElimComp (P := tNat)); [repeat econstructor|..].
  all: try (eapply checkConv; repeat econstructor).
  repeat econstructor.
Qed.

(** A pair checks its second component against the instantiated family. *)
Example inf_pair :
  [ ε |-[ al ] tPair tNat tNat tZero tZero ▹ tSig tNat tNat ].
Proof.
  apply infPair; [repeat econstructor|repeat econstructor|..].
  all: eapply checkConv; repeat econstructor.
Qed.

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
