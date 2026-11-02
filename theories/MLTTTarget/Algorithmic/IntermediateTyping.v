(** Well-formed contexts, types and terms of D5's intermediate tag ai
    have the properties that the generic typing interface asks. Each
    is an [inhabited] declarative judgment, so each field is the
    declarative instance's, after the algorithmic conversions and the
    reductions among its premises are read back as declarative ones.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, where
    the intermediate tag reuses the declarative instance's fields, as
    adapted for D2 in MLTTSigmaId.Algorithmic.IntermediateInstance.
    D2's intermediate typing is the declarative one itself; D3's is in
    [inhabited], since D3's soundness of algorithmic conversion is.

    The file is D3's MLTTUniverses.Algorithmic.IntermediateTyping, with
    the fields of unit, booleans, sums and their codes added.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.IntermediateData,
    MLTTTarget.Algorithmic.IntermediateNeuStructural.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.MLTTTarget.Algorithmic Require Import ConvConvBasics
  IntermediateData IntermediateNeuStructural.

Import WeakDeclarativeTypingProperties WeakDeclarativeTypingData
  IntermediateTypingData.

(** Read the premises at ai as declarative judgments, and leave the
    declarative judgment the goal asks. *)
Ltac int_to_de :=
  intros;
  repeat match goal with
  | h : ConvTypeInt _ _ _ |- _ => apply int_ty_sound in h
  | h : ConvTermInt _ _ _ _ |- _ => apply int_tm_sound in h
  | h : RedTypeInt _ _ _ |- _ => apply int_red_ty_wf in h
  | h : RedTermInt _ _ _ _ |- _ => apply int_red_tm_wf in h
  end;
  uninh; constructor.

Module IntermediateWfTypingProperties.

  #[export, refine] Instance WfCtxIntProperties : WfContextProperties (ta := ai) := {}.
  Proof.
    all: unfold_ai; int_to_de.
    - now eapply (wfc_nil (ta := de)).
    - now eapply (wfc_cons (ta := de)).
    - now eapply (wfc_wft (ta := de)).
    - now eapply (wfc_ty (ta := de)).
    - now eapply (wfc_convty (ta := de)).
    - now eapply (wfc_convtm (ta := de)).
    - now eapply (wfc_redty (ta := de)).
    - now eapply (wfc_redtm (ta := de)).
  Qed.

  #[export, refine] Instance WfTypeBaseIntProperties : WfTypeBaseProperties ai := {}.
  Proof.
    unfold_ai; int_to_de.
    now eapply (wft_wk (ta := de)).
  Qed.

  #[export, refine] Instance WfTypeLevelIntProperties : WfTypeLevelProperties (ta := ai) := {}.
  Proof.
    all: unfold_ai; int_to_de.
    - now eapply (wft_U (ta := de)).
    - now eapply (wft_nat (ta := de)).
    - now eapply (wft_empty (ta := de)).
    - now eapply (wft_unit (ta := de)).
    - now eapply (wft_bool (ta := de)).
    - now eapply (wft_sum (ta := de)).
    - now eapply (wft_el (ta := de)).
  Qed.

  #[export, refine] Instance WfTypeIntProperties : WfTypeProperties ai := {}.
  Proof.
    all: unfold_ai; int_to_de.
    - now eapply (wft_prod (ta := de)).
    - now eapply (wft_sig (ta := de)).
    - now eapply (wft_Id (ta := de)).
  Qed.

  #[export, refine] Instance TypingBaseIntProperties : TypingBaseProperties ai := {}.
  Proof.
    all: unfold_ai; int_to_de.
    - now eapply (ty_wk (ta := de)).
    - now eapply (ty_exp (ta := de)).
    - now eapply (ty_conv (ta := de)).
  Qed.

  #[export, refine] Instance TypingLevelIntProperties : TypingLevelProperties (ta := ai) := {}.
  Proof.
    all: unfold_ai; int_to_de.
    - now eapply (ty_tt (ta := de)).
    - now eapply (ty_true (ta := de)).
    - now eapply (ty_false (ta := de)).
    - now eapply (ty_boolElim (ta := de)).
    - now eapply (ty_inl (ta := de)).
    - now eapply (ty_inr (ta := de)).
    - now eapply (ty_sumElim (ta := de)).
    - now eapply (ty_cU (ta := de)).
    - now eapply (ty_cNat (ta := de)).
    - now eapply (ty_cEmpty (ta := de)).
    - now eapply (ty_cProd (ta := de)).
    - now eapply (ty_cSig (ta := de)).
    - now eapply (ty_cId (ta := de)).
    - now eapply (ty_cUnit (ta := de)).
    - now eapply (ty_cBool (ta := de)).
    - now eapply (ty_cSum (ta := de)).
    - now eapply (ty_cLift (ta := de)).
  Qed.

  #[export, refine] Instance TypingIntProperties : TypingProperties ai := {}.
  Proof.
    all: unfold_ai; int_to_de.
    - now eapply (ty_var (ta := de)).
    - now eapply (ty_lam (ta := de)).
    - now eapply (ty_app (ta := de)).
    - now eapply (ty_zero (ta := de)).
    - now eapply (ty_succ (ta := de)).
    - now eapply (ty_natElim (ta := de)).
    - now eapply (ty_emptyElim (ta := de)).
    - now eapply (ty_pair (ta := de)).
    - now eapply (ty_fst (ta := de)).
    - now eapply (ty_snd (ta := de)).
    - now eapply (ty_refl (ta := de)).
    - now eapply (ty_IdElim (ta := de)).
  Qed.

End IntermediateWfTypingProperties.
