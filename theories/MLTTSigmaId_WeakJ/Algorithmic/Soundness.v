(** Soundness of algorithmic conversion and typing of D2-W for
    declarative typing, with the instances of stability under
    substitution and injectivity of type constructors that the logical
    relation gives, and examples of the bundled judgments.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/Bundled.v at commit 9ca549d, whose soundness
    theorems take those instances as arguments.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    MLTTSigmaId_WeakJ.DeclarativeTyping, MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.AlgorithmicJudgments, MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.AlgorithmicExamples,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.Substitution,
    MLTTSigmaId_WeakJ.TypingProperties.TypeConstructors,
    MLTTSigmaId_WeakJ.Algorithmic.BundledInstances, MLTTSigmaId_WeakJ.Algorithmic.ConvSoundness,
    MLTTSigmaId_WeakJ.Algorithmic.TypingSoundness.

    License: MIT. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances AlgorithmicExamples.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Substitution TypeConstructors.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import BundledInstances ConvSoundness
  TypingSoundness.

Import DeclarativeTypingProperties AlgorithmicTypedConvData
  AlgorithmicTypingData BundledTypingData.

(** ** Soundness *)

Corollary algo_conv_ty_sound_closed Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ |-[al] A ≅ B] -> [Γ |-[de] A ≅ B].
Proof. apply algo_conv_sound_ty. Qed.

Corollary algo_conv_tm_sound_closed Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> [Γ |-[al] t ≅ u : A] ->
  [Γ |-[de] t ≅ u : A].
Proof. apply algo_conv_sound_tm. Qed.

Corollary algo_wf_ty_sound_closed Γ A :
  [|-[de] Γ] -> [Γ |-[al] A] -> [Γ |-[de] A].
Proof.
  intros HΓ HA.
  now eapply algo_typing_sound in HA.
Qed.

(** An inferred type types the term, and is convertible to any other
    type of it. *)
Corollary algo_infer_sound_closed Γ A t :
  [|-[de] Γ] -> [Γ |-[al] t ▹ A] ->
  [Γ |-[de] t : A] × (forall T, [Γ |-[de] t : T] -> [Γ |-[de] A ≅ T]).
Proof.
  intros HΓ Ht.
  split.
  - now eapply algo_typing_sound in Ht.
  - intros T HT.
    eapply (algo_infer_unique (ta := al) algo_conv_sound_ty) in HT as [h _].
    2: eassumption.
    now apply h.
Qed.

Corollary algo_check_sound_closed Γ A t :
  [Γ |-[de] A] -> [Γ |-[al] t ◃ A] -> [Γ |-[de] t : A].
Proof.
  intros HA Ht.
  now eapply algo_typing_sound in Ht.
Qed.

(** ** Examples of the bundled judgments *)

Example bn_check_app : [ ε |-[ bn ] tApp (tLambda tNat (tRel 0)) tZero ◃ tNat ].
Proof.
  split.
  - constructor.
  - repeat constructor.
  - exact check_app.
Qed.

Example bn_conv_beta :
  [ ε |-[ bn ] tApp (tLambda tNat (tRel 0)) tZero ≅ tZero : tNat ].
Proof.
  split.
  - constructor.
  - repeat constructor.
  - eapply algo_check_sound_closed; [repeat constructor | exact check_app].
  - repeat constructor.
  - exact conv_tm_beta.
Qed.

(** A pair checks against its Σ type, so it is typed declaratively. *)
Example bn_check_pair :
  [ ε |-[ bn ] tPair tNat tNat tZero tZero ◃ tSig tNat tNat ].
Proof.
  split.
  - constructor.
  - repeat constructor.
  - eapply checkConv; [exact inf_pair|repeat econstructor].
Qed.
