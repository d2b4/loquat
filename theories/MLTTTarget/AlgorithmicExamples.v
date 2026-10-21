(** Examples of the algorithmic judgments of D5 at its universes,
    decodings, codes and lifts: conversion of universes, of decodings of
    neutral codes, of codes and of lifts of neutral codes, and
    well-formedness, inference and checking with the typed algorithmic
    conversion.

    Source: Written here, following the algorithmic rules of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTTTarget.AlgorithmicJudgments.

    The file is D3's MLTTUniverses.AlgorithmicExamples, unchanged but
    for its imports; the examples of unit, booleans and sums are in
    MLTTTarget.AlgorithmicExamplesUnitBoolSum.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll AlgorithmicJudgments
  AlgorithmicInstances.

Import AlgorithmicTypingData AlgorithmicTypedConvData.

(** * Conversion *)

Example conv_ty_univ : [ ε |-[ al ] U 1 ≅ U 1 ].
Proof. repeat econstructor. Qed.

(** The decoding of a variable code is a neutral type, compared by its
    code. *)
Example conv_ty_red_el : [ ε ,, U 0 |-[ al ] tEl (tRel 0) ≅h tEl (tRel 0) ].
Proof. repeat econstructor. Qed.

(** A decoding of a code is reduced to the type it decodes to. *)
Example conv_ty_el_nat : [ ε |-[ al ] tEl (cNat 0) ≅ tNat ].
Proof.
  eapply typeConvRed.
  - eapply redSuccAlg; [apply elNat | reflexivity].
  - reflexivity.
  - constructor.
Qed.

(** The lift of a neutral code is neutral, one universe up. *)
Example conv_neu_lift :
  [ ε ,, U 0 |-[ al ] cLift (tRel 0) ~ cLift (tRel 0) ▹ U 1 ].
Proof. repeat econstructor. Qed.

(** A lift of a code is reduced to the code one universe up. *)
Example conv_tm_lift_nat : [ ε |-[ al ] cLift (cNat 0) ≅ cNat 1 : U 1 ].
Proof.
  eapply termConvRed.
  - reflexivity.
  - eapply redSuccAlg; [apply liftNat | reflexivity].
  - reflexivity.
  - constructor.
Qed.

(** Codes of Π types are compared by their parts. *)
Example conv_tm_red_cprod :
  [ ε |-[ al ] cProd (cNat 0) (cNat 0) ≅h cProd (cNat 0) (cNat 0) : U 0 ].
Proof. repeat econstructor. Qed.

(** * Typing *)

Example wf_ty_el : [ ε ,, U 0 |-[ al ] tEl (tRel 0) ].
Proof. repeat econstructor. Qed.

Example inf_cU : [ ε |-[ al ] cU 1 0 ▹ U 1 ].
Proof. repeat constructor. Qed.

Example inf_cprod : [ ε |-[ al ] cProd (cNat 0) (cNat 0) ▹ U 0 ].
Proof. repeat econstructor. Qed.

Example inf_clift : [ ε |-[ al ] cLift (cNat 0) ▹ U 1 ].
Proof. repeat econstructor. Qed.

(** Zero checks against the decoding of the code of ℕ, by reducing the
    decoding. *)
Example check_el_nat : [ ε |-[ al ] tZero ◃ tEl (cNat 0) ].
Proof.
  eapply checkConv; [constructor |].
  eapply typeConvRed.
  - reflexivity.
  - eapply redSuccAlg; [apply elNat | reflexivity].
  - constructor.
Qed.

(** The code of an identity type checks its endpoints against the
    decoding of its code. *)
Example inf_cid : [ ε |-[ al ] cId (cNat 0) tZero tZero ▹ U 0 ].
Proof.
  apply infcId; [repeat econstructor | apply check_el_nat | apply check_el_nat].
Qed.
