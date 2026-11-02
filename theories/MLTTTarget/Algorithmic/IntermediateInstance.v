(** Reductions of D5's intermediate tag ai have the properties that the
    generic typing interface asks, and ai is an instance of that
    interface. A reduction at ai is a declarative one in [inhabited],
    whose fields are the declarative instance's, beside the untyped
    reduction it performs, built here from the premises' untyped
    reductions.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    module IntermediateTypingProperties from RedTermIntProperties, as
    adapted for D2 in MLTTSigmaId.Algorithmic.IntermediateInstance.
    The fields of decodings and lifts are written here.

    The file is D3's MLTTUniverses.Algorithmic.IntermediateInstance,
    with the fields of unit, booleans, sums and their codes added.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.IntermediateData,
    MLTTTarget.Algorithmic.IntermediateConv,
    MLTTTarget.Algorithmic.IntermediateNeu,
    MLTTTarget.Algorithmic.IntermediateTyping.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.MLTTTarget.Algorithmic Require Import ConvConvBasics
  IntermediateData IntermediateConv IntermediateNeu IntermediateTyping.

Import WeakDeclarativeTypingProperties WeakDeclarativeTypingData
  IntermediateTypingData.

(** The untyped half of a reduction at ai, from the premises' untyped
    reductions. *)
Ltac int_untyped :=
  repeat match goal with
  | h : RedTypeInt _ _ _ |- _ => apply int_red_ty in h
  | h : RedTermInt _ _ _ _ |- _ => apply int_red_tm in h
  end;
  first
  [ reflexivity
  | assumption
  | apply redalg_one_step; now constructor
  | now apply credalg_wk
  | now apply redalg_app
  | now apply redalg_natElim
  | now apply redalg_natEmpty
  | now apply redalg_fst
  | now apply redalg_snd
  | now apply redalg_idElim
  | now apply redalg_boolElim
  | now apply redalg_sumElim
  | now apply redalg_el
  | now apply redalg_lift
  | etransitivity; eassumption ].

(** A field whose conclusion is a reduction at ai: its declarative half
    is the declarative field [f]. *)
Tactic Notation "by_de" uconstr(f) :=
  intros; split; [int_to_de; now eapply f|int_untyped].

Module IntermediateTypingProperties.
  Export IntermediateConvProperties IntermediateNeuProperties
    IntermediateWfTypingProperties.

  #[export, refine] Instance RedTypeIntProperties : RedTypeProperties ai := {}.
  Proof.
    all: unfold_ai.
    - by_de (redty_wk (ta := de)).
    - intros * []; assumption.
    - int_to_de; now eapply (redty_ty_src (ta := de)).
    - by_de (redty_refl (ta := de)).
    - red; by_de (redty_trans (ta := de)).
  Qed.

  #[export, refine] Instance RedTypeElIntProperties : RedTypeElProperties (ta := ai) := {}.
  Proof.
    all: unfold_ai.
    - by_de (redty_el (ta := de)).
    - by_de (redty_elU (ta := de)).
    - by_de (redty_elNat (ta := de)).
    - by_de (redty_elEmpty (ta := de)).
    - by_de (redty_elProd (ta := de)).
    - by_de (redty_elSig (ta := de)).
    - by_de (redty_elId (ta := de)).
    - by_de (redty_elUnit (ta := de)).
    - by_de (redty_elBool (ta := de)).
    - by_de (redty_elSum (ta := de)).
    - by_de (redty_elLift (ta := de)).
  Qed.

  #[export, refine] Instance RedTermBaseIntProperties : RedTermBaseProperties ai := {}.
  Proof.
    all: unfold_ai.
    - by_de (redtm_wk (ta := de)).
    - intros * []; assumption.
    - int_to_de; now eapply (redtm_ty_src (ta := de)).
    - by_de (redtm_conv (ta := de)).
    - by_de (redtm_refl (ta := de)).
    - red; by_de (redtm_trans (ta := de)).
  Qed.

  #[export, refine] Instance RedTermIntProperties : RedTermProperties ai := {}.
  Proof.
    all: unfold_ai.
    - by_de (redtm_beta (ta := de)).
    - by_de (redtm_natElimZero (ta := de)).
    - by_de (redtm_natElimSucc (ta := de)).
    - by_de (redtm_app (ta := de)).
    - by_de (redtm_natelim (ta := de)).
    - by_de (redtm_emptyelim (ta := de)).
    - by_de (redtm_fst_beta (ta := de)).
    - by_de (redtm_fst (ta := de)).
    - by_de (redtm_snd_beta (ta := de)).
    - by_de (redtm_snd (ta := de)).
  Qed.

  #[export, refine] Instance RedTermLevelIntProperties : RedTermLevelProperties (ta := ai) := {}.
  Proof.
    all: unfold_ai.
    - by_de (redtm_idElimRefl (ta := de)).
    - by_de (redtm_idElim (ta := de)).
    - by_de (redtm_boolElimTrue (ta := de)).
    - by_de (redtm_boolElimFalse (ta := de)).
    - by_de (redtm_boolElim (ta := de)).
    - by_de (redtm_sumElimInl (ta := de)).
    - by_de (redtm_sumElimInr (ta := de)).
    - by_de (redtm_sumElim (ta := de)).
    - by_de (redtm_lift (ta := de)).
    - by_de (redtm_liftU (ta := de)).
    - by_de (redtm_liftNat (ta := de)).
    - by_de (redtm_liftEmpty (ta := de)).
    - by_de (redtm_liftProd (ta := de)).
    - by_de (redtm_liftSig (ta := de)).
    - by_de (redtm_liftId (ta := de)).
    - by_de (redtm_liftUnit (ta := de)).
    - by_de (redtm_liftBool (ta := de)).
    - by_de (redtm_liftSum (ta := de)).
  Qed.

  #[export] Instance IntermediateTypingProperties :
    GenericTypingProperties ai _ _ _ _ _ _ _ _ := {}.

End IntermediateTypingProperties.

(** ** Examples *)

Import IntermediateTypingProperties.

Example int_red_elNat : [ε |-[ai] tEl (cNat 0) ⤳* tNat].
Proof.
  apply redty_elNat; do 2 constructor.
Qed.
