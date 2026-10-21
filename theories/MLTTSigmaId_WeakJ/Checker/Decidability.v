(** Decidability of declarative typing in D2-W: well-formed
    contexts and types, typing at a given type, and whether a term has
    any type, each decided by the algorithmic checker with its
    soundness and completeness. The decisions are Defined, but they do
    not compute to an answer, since the normalisation proofs they use
    are opaque.

    Source: Written here, following LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/Decidability.v at commit 9ca549d, whose
    function check decides typing at a well-formed type; the other
    decisions are written here.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.AlgorithmicJudgments,
    MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.Substitution,
    MLTTSigmaId_WeakJ.TypingProperties.TypeConstructors,
    MLTTSigmaId_WeakJ.Algorithmic.Soundness,
    MLTTSigmaId_WeakJ.Algorithmic.TypingCompleteness,
    MLTTSigmaId_WeakJ.Checker.DecisionBasics,
    MLTTSigmaId_WeakJ.Checker.TypingDecision.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeInstance
  Substitution TypeConstructors.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import Soundness TypingCompleteness.
From Loquat.MLTTSigmaId_WeakJ.Checker Require Import DecisionBasics TypingDecision.

Import DeclarativeTypingProperties AlgorithmicTypingData AlgorithmicTypedConvData.

(** ** Algorithmic typing, in a well-formed context *)

Definition algo_infer_dec Γ t :
  [|-[de] Γ] -> infer_dec (fun A => [Γ |-[al] t ▹ A]) :=
  fun HΓ => fst (_typing_dec t Γ HΓ).

Definition algo_wf_ty_dec Γ A :
  [|-[de] Γ] -> dec ([Γ |-[al] A]) :=
  fun HΓ => snd (_typing_dec A Γ HΓ).

Definition algo_check_dec Γ t A :
  [|-[de] Γ] -> [Γ |-[de] A] -> dec ([Γ |-[al] t ◃ A]) :=
  fun HΓ HA => check_dec Γ t A HΓ HA (algo_infer_dec Γ t HΓ).

(** ** Declarative typing *)

(** Typing at a well-formed type is decidable. *)
Definition typing_dec Γ t A :
  [|-[de] Γ] -> [Γ |-[de] A] -> dec ([Γ |-[de] t : A]).
Proof.
  intros HΓ HA.
  destruct (algo_check_dec Γ t A HΓ HA) as [H|H].
  - left ; now eapply algo_check_sound_closed.
  - right ; intros Ht.
    now eapply H, algo_check_complete_closed.
Defined. (* computes: a decider, run by reduction *)

(** Whether a term has a type is decidable, and the decision gives
    one. *)
Definition well_typed_dec Γ t :
  [|-[de] Γ] -> infer_dec (fun A => [Γ |-[de] t : A]).
Proof.
  intros HΓ.
  destruct (algo_infer_dec Γ t HΓ) as [[A HA]|H].
  - left ; exists A.
    now eapply algo_infer_sound_closed.
  - right ; intros A (A'&HA'&_)%algo_infer_complete_closed.
    now eapply H.
Defined. (* computes: a decider, run by reduction *)

Definition wf_ty_dec Γ A :
  [|-[de] Γ] -> dec ([Γ |-[de] A]).
Proof.
  intros HΓ.
  destruct (algo_wf_ty_dec Γ A HΓ) as [H|H].
  - left ; now eapply algo_wf_ty_sound_closed.
  - right ; intros HA.
    now eapply H, algo_wf_ty_complete_closed.
Defined. (* computes: a decider, run by reduction *)

Definition wf_ctx_dec Γ : dec ([|-[de] Γ]).
Proof.
  induction Γ as [|A Γ IH].
  - left ; constructor.
  - destruct IH as [HΓ|HΓ].
    2: right ; intros H ; inversion H ; eauto.
    destruct (wf_ty_dec Γ A HΓ) as [HA|HA].
    + left ; now constructor.
    + right ; intros H ; inversion H ; eauto.
Defined. (* computes: a decider, run by reduction *)
