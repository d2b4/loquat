(** Completeness and decision of algorithmic typing of the MLTT core
    over untyped conversion: a declarative typing is an algorithmic one
    over untyped conversion, and in a well-formed context inference,
    well-formedness of types and checking against a well-formed type
    over untyped conversion are decidable.

    Source: Written here. LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), at
    commit 9ca549d, checks types with uconv by a separate checker with
    its own termination proof (theories/Checkers/UntypedTermination.v);
    here the decisions are those of typing over typed conversion,
    carried across by the translations between the two typings.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.AlgorithmicJudgments, MLTT.AlgorithmicInstances,
    MLTT.TypingProperties.DeclarativeInstance,
    MLTT.TypingProperties.Substitution,
    MLTT.TypingProperties.TypeConstructors, MLTT.TypingProperties.Boundary,
    MLTT.Algorithmic.TypingCompleteness, MLTT.Algorithmic.UTyping,
    MLTT.Algorithmic.UTypingTyped, MLTT.Checker.DecisionBasics,
    MLTT.Checker.TypingDecision, MLTT.Checker.Decidability.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTT.TypingProperties Require Import DeclarativeInstance
  Substitution TypeConstructors Boundary.
From Loquat.MLTT.Algorithmic Require Import TypingCompleteness UTyping
  UTypingTyped.
From Loquat.MLTT.Checker Require Import DecisionBasics TypingDecision
  Decidability.

Import DeclarativeTypingProperties AlgorithmicTypingData
  AlgorithmicTypedConvData UntypedTypingData.

(** ** Completeness *)

Corollary ual_wf_ty_complete_closed Γ A :
  [Γ |-[de] A] -> [Γ |-[ual] A].
Proof.
  intros HA.
  destruct al_ual_typing as [Hty _].
  eapply Hty.
  - now eapply wfc_wft.
  - now eapply algo_wf_ty_complete_closed.
Qed.

Corollary ual_infer_complete_closed Γ A t :
  [Γ |-[de] t : A] ->
  ∑ A', [Γ |-[ual] t ▹ A'] × [Γ |-[de] A' ≅ A].
Proof.
  intros Ht.
  destruct (algo_infer_complete_closed _ _ _ Ht) as (A'&Hinf&Hconv).
  exists A' ; split ; [|assumption].
  destruct al_ual_typing as (_ & Hinf' & _).
  eapply Hinf' ; tea.
  now eapply wfc_ty.
Qed.

Corollary ual_check_complete_closed Γ A t :
  [Γ |-[de] t : A] -> [Γ |-[ual] t ◃ A].
Proof.
  intros Ht.
  destruct al_ual_typing as (_ & _ & _ & Hchk).
  eapply Hchk.
  - now eapply wfc_ty.
  - now eapply boundary_tm.
  - now eapply algo_check_complete_closed.
Qed.

(** ** Decisions, in a well-formed context *)

Definition ual_infer_dec Γ t :
  [|-[de] Γ] -> infer_dec (fun A => [Γ |-[ual] t ▹ A]).
Proof.
  intros HΓ.
  destruct (algo_infer_dec Γ t HΓ) as [[A HA]|HA].
  - left ; exists A.
    now eapply al_ual_typing.
  - right ; intros A HA'.
    eapply HA, ual_al_typing ; eassumption.
Defined. (* computes: a decider, run by reduction *)

Definition ual_wf_ty_dec Γ A :
  [|-[de] Γ] -> dec ([Γ |-[ual] A]).
Proof.
  intros HΓ.
  destruct (algo_wf_ty_dec Γ A HΓ) as [HA|HA].
  - left ; now eapply al_ual_typing.
  - right ; intros HA'.
    eapply HA, ual_al_typing ; eassumption.
Defined. (* computes: a decider, run by reduction *)

Definition ual_check_dec Γ t A :
  [|-[de] Γ] -> [Γ |-[de] A] -> dec ([Γ |-[ual] t ◃ A]).
Proof.
  intros HΓ HA.
  destruct (algo_check_dec Γ t A HΓ HA) as [Ht|Ht].
  - left ; now eapply al_ual_typing.
  - right ; intros Ht'.
    eapply Ht, ual_al_typing ; eassumption.
Defined. (* computes: a decider, run by reduction *)
