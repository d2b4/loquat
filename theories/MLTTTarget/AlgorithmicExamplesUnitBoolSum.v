(** Examples of the algorithmic judgments of D5 at unit, booleans, sums
    and their codes: conversion by η at the unit type, of booleans and
    injections, of neutral eliminators and of codes, and
    well-formedness, inference and checking with the typed algorithmic
    conversion.

    Source: Written here, in the form of
    MLTTTarget.AlgorithmicExamples, D3's examples of its universes.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.AlgorithmicJudgments, MLTTTarget.AlgorithmicInstances.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll AlgorithmicJudgments
  AlgorithmicInstances.

Import AlgorithmicTypingData AlgorithmicTypedConvData.

(** * Conversion *)

Example conv_ty_sum : [ ε |-[ al ] tSum tUnit tBool ≅ tSum tUnit tBool ].
Proof. repeat econstructor. Qed.

(** A variable of the unit type is convertible to [tTt], by η. *)
Example conv_tm_unit_eta : [ ε ,, tUnit |-[ al ] tRel 0 ≅ tTt : tUnit ].
Proof. repeat econstructor. Qed.

Example conv_tm_red_true : [ ε |-[ al ] tTrue ≅h tTrue : tBool ].
Proof. constructor. Qed.

(** Injections are compared by their arguments, whatever their
    annotations. *)
Example conv_tm_red_inl :
  [ ε |-[ al ] tInl tBool tUnit tTrue ≅h tInl tBool tBool tTrue : tSum tBool tUnit ].
Proof. repeat econstructor. Qed.

(** The eliminators of booleans and sums on a variable are neutral. *)
Example conv_neu_boolElim :
  [ ε ,, tBool |-[ al ] tBoolElim tBool tFalse tTrue (tRel 0)
      ~ tBoolElim tBool tFalse tTrue (tRel 0) ▹ tBool ].
Proof. eapply (neuBoolElimCong (P := tBool)); repeat econstructor. Qed.

Example conv_neu_sumElim :
  [ ε ,, tSum tUnit tBool |-[ al ] tSumElim tUnit tBool tBool tTrue (tRel 0) (tRel 0)
      ~ tSumElim tUnit tBool tBool tTrue (tRel 0) (tRel 0) ▹ tBool ].
Proof. eapply (neuSumElimCong (P := tBool)); repeat econstructor. Qed.

(** Codes of sums are compared by their parts. *)
Example conv_tm_red_csum :
  [ ε |-[ al ] cSum (cUnit 0) (cBool 0) ≅h cSum (cUnit 0) (cBool 0) : U 0 ].
Proof. repeat econstructor. Qed.

(** * Typing *)

Example wf_ty_sum : [ ε |-[ al ] tSum tUnit tBool ].
Proof. repeat constructor. Qed.

Example inf_boolElim : [ ε |-[ al ] tBoolElim tBool tFalse tTrue tTrue ▹ tBool ].
Proof. eapply (infBoolElim (P := tBool)); repeat econstructor. Qed.

Example inf_inr : [ ε |-[ al ] tInr tUnit tBool tFalse ▹ tSum tUnit tBool ].
Proof. repeat econstructor. Qed.

Example inf_sumElim :
  [ ε |-[ al ] tSumElim tUnit tBool tBool tTrue (tRel 0) (tInl tUnit tBool tTt) ▹ tBool ].
Proof. eapply (infSumElim (P := tBool)); repeat econstructor. Qed.

Example inf_csum : [ ε |-[ al ] cSum (cUnit 0) (cBool 0) ▹ U 0 ].
Proof. repeat econstructor. Qed.

(** [tTt] checks against the decoding of the code of the unit type, by
    reducing the decoding. *)
Example check_el_unit : [ ε |-[ al ] tTt ◃ tEl (cUnit 0) ].
Proof.
  eapply checkConv; [constructor |].
  eapply typeConvRed.
  - reflexivity.
  - eapply redSuccAlg; [apply elUnit | reflexivity].
  - constructor.
Qed.
