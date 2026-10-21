(** The cases of D5's fundamental lemma for unit and booleans: their
    types and terms, the eliminator of booleans and its β rules, η for
    unit, their codes, and the decoding and lifts of those codes.

    Source: Written here, in the form of D5's
    MLTTTarget.Fundamental.CasesTyping, .CasesConv and .CasesConvCodes
    (D3's, following LogRel-Coq at commit 9ca549d, file
    theories/Fundamental.v), for the validity of
    MLTTTarget.Validity.Introductions.Unit, .Bool and .CodesUnitBoolSum.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.Validity.Validity, .Structural,
    MLTTTarget.Validity.Introductions.Universe, .Unit, .Bool,
    .CodesUnitBoolSum, MLTTTarget.Fundamental.Definitions, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Universe
  Unit Bool CodesUnitBoolSum.
From Loquat.MLTTTarget.Fundamental Require Import Definitions.

Section CasesUnitBool.
  Context `{GenericTypingProperties}.

  (** ** Types *)

  Lemma FundTyUnit {Γ} : FundCon Γ -> FundTy Γ tUnit.
  Proof. intros hΓ; exists 0; exact (VTyEq_unit hΓ). Qed.

  Lemma FundTyBool {Γ} : FundCon Γ -> FundTy Γ tBool.
  Proof. intros hΓ; exists 0; exact (VTyEq_bool hΓ). Qed.

  (** ** Terms *)

  Lemma FundTmTt {Γ} : FundCon Γ -> FundTm Γ tUnit tTt.
  Proof. intros hΓ; exists 0; exact (VTmEq_tt hΓ). Qed.

  Lemma FundTmTrue {Γ} : FundCon Γ -> FundTm Γ tBool tTrue.
  Proof. intros hΓ; exists 0; exact (VTmEq_true hΓ). Qed.

  Lemma FundTmFalse {Γ} : FundCon Γ -> FundTm Γ tBool tFalse.
  Proof. intros hΓ; exists 0; exact (VTmEq_false hΓ). Qed.

  Lemma FundTmBoolElim {Γ P ht hf b} :
    FundTy (Γ ,, tBool) P -> FundTm Γ P[tTrue..] ht ->
    FundTm Γ P[tFalse..] hf -> FundTm Γ tBool b ->
    FundTm Γ P[b..] (tBoolElim P ht hf b).
  Proof.
    intros [l1 hP] [l2 ht'] [l3 hf'] [l4 hb]; exists (l1 + l2 + l3 + l4).
    apply VTmEq_boolElim; fund_up.
  Qed.

  (** ** Codes *)

  Lemma FundTmcUnit {Γ l} : FundCon Γ -> FundTm Γ (U l) (cUnit l).
  Proof. intros hΓ; exists (S l); apply VTmEq_cUnit; [exact hΓ|lia]. Qed.

  Lemma FundTmcBool {Γ l} : FundCon Γ -> FundTm Γ (U l) (cBool l).
  Proof. intros hΓ; exists (S l); apply VTmEq_cBool; [exact hΓ|lia]. Qed.

  (** ** Decoding *)

  Lemma FundTyEqElUnit {Γ l} :
    FundCon Γ -> FundTyEq Γ (tEl (cUnit l)) tUnit.
  Proof. intros hΓ; exists 0; exact (VTyEq_El_cUnit hΓ). Qed.

  Lemma FundTyEqElBool {Γ l} :
    FundCon Γ -> FundTyEq Γ (tEl (cBool l)) tBool.
  Proof. intros hΓ; exists 0; exact (VTyEq_El_cBool hΓ). Qed.

  (** ** Conversion of terms *)

  Lemma FundTmEqUnitEta {Γ t t'} :
    FundTm Γ tUnit t -> FundTm Γ tUnit t' -> FundTmEq Γ tUnit t t'.
  Proof.
    intros [l1 ht] [l2 ht']; exists (l1 + l2); apply VTmEq_unit_eta; fund_up.
  Qed.

  Lemma FundTmEqBoolElimCong {Γ P P' ht ht' hf hf' b b'} :
    FundTyEq (Γ ,, tBool) P P' -> FundTmEq Γ P[tTrue..] ht ht' ->
    FundTmEq Γ P[tFalse..] hf hf' -> FundTmEq Γ tBool b b' ->
    FundTmEq Γ P[b..] (tBoolElim P ht hf b) (tBoolElim P' ht' hf' b').
  Proof.
    intros [l1 hP] [l2 ht''] [l3 hf''] [l4 hb]; exists (l1 + l2 + l3 + l4).
    apply VTmEq_boolElim; fund_up.
  Qed.

  Lemma FundTmEqBoolElimTrue {Γ P ht hf} :
    FundTy (Γ ,, tBool) P -> FundTm Γ P[tTrue..] ht ->
    FundTm Γ P[tFalse..] hf ->
    FundTmEq Γ P[tTrue..] (tBoolElim P ht hf tTrue) ht.
  Proof.
    intros [l1 hP] [l2 ht'] [l3 hf']; exists (l1 + l2 + l3).
    apply VTmEq_boolElim_true; fund_up.
  Qed.

  Lemma FundTmEqBoolElimFalse {Γ P ht hf} :
    FundTy (Γ ,, tBool) P -> FundTm Γ P[tTrue..] ht ->
    FundTm Γ P[tFalse..] hf ->
    FundTmEq Γ P[tFalse..] (tBoolElim P ht hf tFalse) hf.
  Proof.
    intros [l1 hP] [l2 ht'] [l3 hf']; exists (l1 + l2 + l3).
    apply VTmEq_boolElim_false; fund_up.
  Qed.

  (** ** Conversion of codes *)

  Lemma FundTmEqcLiftUnit {Γ l} :
    FundCon Γ -> FundTmEq Γ (U (S l)) (cLift (cUnit l)) (cUnit (S l)).
  Proof.
    intros hΓ; exists (S (S l)); apply VTmEq_cLift_cUnit; [exact hΓ|lia].
  Qed.

  Lemma FundTmEqcLiftBool {Γ l} :
    FundCon Γ -> FundTmEq Γ (U (S l)) (cLift (cBool l)) (cBool (S l)).
  Proof.
    intros hΓ; exists (S (S l)); apply VTmEq_cLift_cBool; [exact hΓ|lia].
  Qed.

End CasesUnitBool.
