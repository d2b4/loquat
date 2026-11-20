(** Decidability of D5's judgments. Typing: algorithmic inference,
    checking and well-formedness of types in a well-formed context,
    and, with soundness and completeness of algorithmic typing,
    declarative typing, well-formedness of types and of contexts.
    Conversion, for well-typed sides: typed algorithmic conversion, and
    with its soundness and completeness declarative conversion.
    Declarative derivations of D5 come from its logical relation in
    [Prop], so the declarative decisions are of [inhabited] judgments,
    and the preconditions of those of typing are [inhabited] too.

    Source: Adapted from MLTTSigmaId.Checker.Decidability and
    MLTTSigmaId.Checker.ConvDecisionClosed, which follow LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), at commit 9ca549d: theories/Decidability.v,
    which combines termination, soundness and completeness of the
    checker, as the part on conversion does for the decision of
    conversion. Until 2026-11-19 that part was the file
    Checker/ConvDecisionClosed.v.

    The file is D3's MLTTUniverses.Checker.Decidability, unchanged but
    for its imports.

    System: MLTTTarget. Layer: algorithms.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.Algorithmic Require Import TypingCompleteness
  ConvSoundness ConvCompleteness.
From Loquat.MLTTTarget.Checker Require Import DecisionBasics
  TypingDecisionBasics CheckDecision TypingDecision DeepNormType
  ConvDecision.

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
Defined. (* computes: a decider, run by reduction in D5; stuck on opaque proofs in D3: docs/experiments/decider-timing.md *)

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

(** ** Conversion, for well-typed sides *)

(** Every well-formed type and well-typed term deeply normalises, so
    the decision applies to them. *)

Definition algo_conv_ty_dec Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> dec ([Γ |-[al] A ≅ B]).
Proof.
  intros HA HB.
  exact (fst (snd (snd (snd (snd _conv_dec)))) _ _ (dnorm_ty_complete_type HA)
    B (inhabits HA) (inhabits HB)).
Defined. (* computes: a decider, run by reduction *)

Definition algo_conv_tm_dec Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> dec ([Γ |-[al] t ≅ u : A]).
Proof.
  intros Ht Hu.
  exact (fst _conv_dec _ _ _ (dnorm_tm_complete_type Ht)
    u (inhabits Ht) (inhabits Hu)).
Defined. (* computes: a decider, run by reduction *)

(** With soundness and completeness of algorithmic conversion,
    declarative conversion between well-formed types, and between
    terms of a type, is decidable. *)

Definition conv_ty_dec Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> dec (inhabited ([Γ |-[de] A ≅ B])).
Proof.
  intros HA HB.
  destruct (algo_conv_ty_dec Γ A B HA HB) as [Hc|Hc].
  - left; exact (algo_conv_sound_ty _ _ _ HA HB Hc).
  - right; intros [Hc']; destruct (algo_conv_ty_complete Hc') as [c]; exact (Hc c).
Defined. (* computes: a decider, run by reduction in D5; stuck on opaque proofs in D3: docs/experiments/decider-timing.md *)

Definition conv_tm_dec Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> dec (inhabited ([Γ |-[de] t ≅ u : A])).
Proof.
  intros Ht Hu.
  destruct (algo_conv_tm_dec Γ A t u Ht Hu) as [Hc|Hc].
  - left; exact (algo_conv_sound_tm _ _ _ _ Ht Hu Hc).
  - right; intros [Hc']; destruct (algo_conv_tm_complete Hc') as [c]; exact (Hc c).
Defined. (* computes: a decider, run by reduction in D5; stuck on opaque proofs in D3: docs/experiments/decider-timing.md *)
