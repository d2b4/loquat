(** Decidability of typing in D5: algorithmic inference, checking and
    well-formedness of types in a well-formed context, and, with
    soundness and completeness of algorithmic typing, declarative
    typing, well-formedness of types and of contexts. Declarative
    derivations of D5 come from its logical relation in [Prop], so the
    declarative decisions are of [inhabited] judgments, and their
    preconditions are [inhabited] too.

    Source: Adapted from MLTTSigmaId.Checker.Decidability, which
    follows LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d:
    theories/Decidability.v, which combines termination, soundness and
    completeness of the checker.

    The file is D3's MLTTUniverses.Checker.Decidability, unchanged but
    for its imports.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.Algorithmic.TypingCompleteness,
    MLTTTarget.Checker.DecisionBasics,
    MLTTTarget.Checker.TypingDecisionBasics,
    MLTTTarget.Checker.CheckDecision,
    MLTTTarget.Checker.TypingDecision.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.Algorithmic Require Import TypingCompleteness.
From Loquat.MLTTTarget.Checker Require Import DecisionBasics
  TypingDecisionBasics CheckDecision TypingDecision.

Import DeclarativeTypingData AlgorithmicTypingData AlgorithmicTypedConvData.

(** ** Algorithmic typing, in a well-formed context *)

Definition algo_infer_dec Γ t :
  inhabited ([|-[de] Γ]) -> infer_dec (fun A => [Γ |-[al] t ▹ A]) :=
  fun wΓ => fst (_typing_dec t Γ wΓ).

Definition algo_wf_ty_dec Γ A :
  inhabited ([|-[de] Γ]) -> dec ([Γ |-[al] A]) :=
  fun wΓ => snd (_typing_dec A Γ wΓ).

Definition algo_check_dec Γ t A :
  inhabited ([|-[de] Γ]) -> inhabited ([Γ |-[de] A]) ->
  dec ([Γ |-[al] t ◃ A]) :=
  fun wΓ hA => check_dec Γ t A wΓ hA (algo_infer_dec Γ t wΓ).

(** ** Declarative typing *)

(** Typing at a well-formed type is decidable. *)
Definition typing_dec Γ t A :
  inhabited ([|-[de] Γ]) -> inhabited ([Γ |-[de] A]) ->
  dec (inhabited ([Γ |-[de] t : A])).
Proof.
  intros wΓ hA.
  destruct (algo_check_dec Γ t A wΓ hA) as [H|H].
  - left ; exact (check_sound hA H).
  - right ; intros [Ht].
    destruct (algo_check_complete Γ A t Ht) as [H'] ; exact (H H').
Defined. (* computes: a decider, run by reduction *)

(** Whether a term has a type is decidable, and the decision gives
    one. *)
Definition well_typed_dec Γ t :
  inhabited ([|-[de] Γ]) -> infer_dec (fun A => inhabited ([Γ |-[de] t : A])).
Proof.
  intros wΓ.
  destruct (algo_infer_dec Γ t wΓ) as [[A HA]|H].
  - left ; exists A ; exact (inf_sound wΓ HA).
  - right ; intros A [Ht].
    destruct (algo_infer_complete Γ A t Ht) as [[A' [HA' _]]].
    exact (H A' HA').
Defined. (* computes: a decider, run by reduction *)

Definition wf_ty_dec Γ A :
  inhabited ([|-[de] Γ]) -> dec (inhabited ([Γ |-[de] A])).
Proof.
  intros wΓ.
  destruct (algo_wf_ty_dec Γ A wΓ) as [H|H].
  - left ; exact (wf_sound wΓ H).
  - right ; intros [HA].
    destruct (algo_wf_ty_complete Γ A HA) as [H'] ; exact (H H').
Defined. (* computes: a decider, run by reduction *)

Definition wf_ctx_dec Γ : dec (inhabited ([|-[de] Γ])).
Proof.
  induction Γ as [|A Γ IH].
  - left ; do 2 constructor.
  - destruct IH as [wΓ|wΓ].
    2: right ; intros [H] ; inversion H ; subst ; eauto using inhabits.
    destruct (wf_ty_dec Γ A wΓ) as [HA|HA].
    + left ; destruct wΓ as [wΓ'], HA as [HA'] ; now do 2 constructor.
    + right ; intros [H] ; inversion H ; subst ; eauto using inhabits.
Defined. (* computes: a decider, run by reduction *)
