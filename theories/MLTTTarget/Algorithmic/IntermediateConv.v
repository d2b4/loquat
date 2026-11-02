(** The conversions of D5's intermediate tag ai have the properties
    that the generic typing interface asks: conversion of types and of
    terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    instances ConvTypeAlgProperties, ConvTermAlgProperties and their
    intermediate counterparts, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvInstances and
    MLTTSigmaId.Algorithmic.IntermediateConv. D5 proves each field once,
    at ai, and reads the declarative facts off [inhabited] statements.
    The fields of universes, decodings and codes are written here.

    The file is D3's MLTTUniverses.Algorithmic.IntermediateConv, with
    the fields of unit, booleans, sums and their codes added; η for
    unit reduces both sides to weak-head normal forms, by
    MLTTTarget.TypingProperties.Normalisation and NormalisationType.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.Normalisation,
    MLTTTarget.TypingProperties.NormalisationType,
    MLTTTarget.Algorithmic.ConvProperties,
    MLTTTarget.Algorithmic.ConvWeakening,
    MLTTTarget.Algorithmic.ConvSoundness,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.ConvSymmetry,
    MLTTTarget.Algorithmic.ConvTransitivity,
    MLTTTarget.Algorithmic.IntermediateData.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries Stability ConvCtx Normalisation NormalisationType.
From Loquat.MLTTTarget.Algorithmic Require Import ConvProperties ConvWeakening
  ConvSoundness ConvConvBasics ConvSymmetry ConvTransitivity IntermediateData.

Import DeclarativeTypingData AlgorithmicTypedConvData IntermediateTypingData.

(** ** Weak-head normal forms of well-typed functions and pairs *)

Lemma isWfFun_whnf_int {Γ A B f} : isWfFun (ta := ai) Γ A B f -> whnf f.
Proof.
  intros [|? [_ T d _]]; [constructor|].
  constructor; exact (fst (fst (snd (snd algo_conv_wh)) _ _ _ _ d)).
Qed.

Lemma isWfPair_whnf_int {Γ A B p} : isWfPair (ta := ai) Γ A B p -> whnf p.
Proof.
  intros [|? [_ T d _]]; [constructor|].
  constructor; exact (fst (fst (snd (snd algo_conv_wh)) _ _ _ _ d)).
Qed.

(** ** Instances *)

Module IntermediateConvProperties.

  #[export, refine] Instance ConvTypeLevelIntProperties : ConvTypeLevelProperties (ta := ai) := {}.
  Proof.
    all: unfold_ai.
    - intros * [w d]; split.
      + destruct w as [[ha ha']]; constructor; split; now econstructor.
      + exact (fst (snd (snd (snd (snd algo_conv_tm_el)))) _ _ _ _ d _ redIdAlg).
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor].
    - intros * [wA dA] [wB dB]; split.
      + destruct wA as [[hA hA']], wB as [[hB hB']].
        constructor; split; now constructor.
      + econstructor; [constructor|constructor|now constructor].
  Qed.

  #[export, refine] Instance ConvTypeIntProperties : ConvTypeProperties ai := {}.
  Proof.
    all: unfold_ai.
    - intros * hA [wA dA] [wB dB]; split.
      + destruct wA as [[_ hA']], wB as [[hB hB']], hA as [hA].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        destruct (fst (stability1 _ _ _ (TypeSym c)) _ hB') as [hB''].
        constructor; split; now constructor.
      + econstructor; [constructor|constructor|now constructor].
    - intros * hA [wA dA] [wB dB]; split.
      + destruct wA as [[_ hA']], wB as [[hB hB']], hA as [hA].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        destruct (fst (stability1 _ _ _ (TypeSym c)) _ hB') as [hB''].
        constructor; split; now constructor.
      + econstructor; [constructor|constructor|now constructor].
    - intros * [wA dA] [wx dx] [wy dy]; split.
      + destruct wA as [[hA hA']], wx as [[hx hx']], wy as [[hy hy']].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        constructor; split; constructor; tea; now eapply wfTermConv.
      + econstructor; [constructor|constructor|now constructor].
  Qed.

  #[export, refine] Instance ConvTypeBaseIntProperties : ConvTypeBaseProperties ai := {}.
  Proof.
    all: unfold_ai.
    - intros Γ; split.
      + intros A B [w d]; split.
        * destruct w as [[hA hB]]; now constructor.
        * apply (fst algo_conv_sym _ _ _ d); destruct w as [[hA hB]]; constructor; tea.
          exact (ctx_refl _ (boundary_ty_ctx hA)).
      + intros A B C [w d] [w' d']; split.
        * destruct w as [[hA _]], w' as [[_ hC]]; now constructor.
        * apply (fst algo_conv_trans _ _ _ d); [..|exact d'].
          all: destruct w as [[hA hB]], w' as [[_ hC]]; now constructor.
    - intros * wΔ [w d]; split.
      + destruct w as [[hA hB]], wΔ as [wΔ]; constructor.
        split; [exact (fst (snd typing_wk) _ _ hA _ ρ wΔ)
          |exact (fst (snd typing_wk) _ _ hB _ ρ wΔ)].
      + exact (fst algo_conv_wk _ _ _ d _ ρ).
    - intros * [wA rA] [wB rB] [_ d]; split.
      + destruct wA as [[hA _ _]], wB as [[hB _ _]]; now constructor.
      + exact (algo_conv_ty_expand _ _ _ _ _ rA rB d).
  Qed.

  #[export, refine] Instance ConvTermBaseIntProperties : ConvTermBaseProperties ai := {}.
  Proof.
    all: unfold_ai.
    - intros Γ A; split.
      + intros t u [w d]; split.
        * destruct w as [[ht hu]]; now constructor.
        * apply (fst (snd (snd (snd (snd algo_conv_sym)))) _ _ _ _ d).
          all: destruct w as [[ht hu]]; constructor; tea.
          exact (ctx_refl _ (boundary_tm_ctx ht)).
      + intros t u v [w d] [w' d']; split.
        * destruct w as [[ht _]], w' as [[_ hv]]; now constructor.
        * apply (fst (snd (snd (snd (snd algo_conv_trans)))) _ _ _ _ d); [..|exact d'].
          all: destruct w as [[ht hu]], w' as [[_ hv]]; now constructor.
    - intros * [w d] [wA dA]; split.
      + destruct w as [[ht hu]], wA as [[hA hA']].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        constructor; split; now eapply wfTermConv.
      + apply (algo_conv_retype d).
        all: destruct w as [[ht hu]], wA as [[hA hA']]; try now constructor.
        exact (algo_conv_sound_ty _ _ _ hA hA' dA).
    - intros * wΔ [w d]; split.
      + destruct w as [[ht hu]], wΔ as [wΔ]; constructor.
        split; [exact (fst (snd (snd typing_wk)) _ _ _ ht _ ρ wΔ)
          |exact (fst (snd (snd typing_wk)) _ _ _ hu _ ρ wΔ)].
      + exact (fst (snd (snd (snd (snd algo_conv_wk)))) _ _ _ _ d _ ρ).
    - intros * [wt rt] [wu ru] hA ht' hu' _ [_ d]; split.
      + destruct wt as [[ht _ _]], wu as [[hu _ _]]; now constructor.
      + exact (algo_conv_tm_expand _ _ _ _ _ _ _ redIdAlg rt ru d).
  Qed.

  #[export, refine] Instance ConvTermLevelIntProperties : ConvTermLevelProperties (ta := ai) := {}.
  Proof.
    all: unfold_ai.
    - intros * ht hu; split; [destruct ht as [ht], hu as [hu]; constructor; split; tea|].
      destruct (normalising_type _ ltac:(destruct ht as [ht]; exact (tm_norm ht)))
        as [nt rt wt].
      destruct (normalising_type _ ltac:(destruct hu as [hu]; exact (tm_norm hu)))
        as [nu ru wu].
      econstructor; [constructor|exact rt|exact ru|now constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor|constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor|constructor].
    - intros * hA hB [wA dA] [wB dB] [wa da]; split.
      + destruct hA as [hA], hB as [hB], wA as [[_ hA']], wB as [[_ hB']],
          wa as [[ha ha']].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [cA].
        destruct (algo_conv_sound_ty _ _ _ hB hB' dB) as [cB].
        constructor; split; [now constructor|].
        eapply wfTermConv; [constructor; tea; now eapply wfTermConv|].
        now apply TypeSym, TypeSumCong.
      + econstructor; [constructor|constructor|constructor|now constructor].
    - intros * hA hB [wA dA] [wB dB] [wb db]; split.
      + destruct hA as [hA], hB as [hB], wA as [[_ hA']], wB as [[_ hB']],
          wb as [[hb hb']].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [cA].
        destruct (algo_conv_sound_ty _ _ _ hB hB' dB) as [cB].
        constructor; split; [now constructor|].
        eapply wfTermConv; [constructor; tea; now eapply wfTermConv|].
        now apply TypeSym, TypeSumCong.
      + econstructor; [constructor|constructor|constructor|now constructor].
    - intros * wΓ hj; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor|constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor|constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor|constructor].
    - intros * ha [wa da] [wb db]; split.
      + destruct wa as [[_ ha']], wb as [[hb hb']], ha as [ha].
        destruct (algo_conv_sound_tm _ _ _ _ ha ha' da) as [ca].
        destruct (fst (snd (stability1 _ _ _ (TypeSym (TypeElCong ca)))) _ _ hb') as [hb''].
        constructor; split; now constructor.
      + econstructor; [constructor|constructor|constructor|now constructor].
    - intros * ha [wa da] [wb db]; split.
      + destruct wa as [[_ ha']], wb as [[hb hb']], ha as [ha].
        destruct (algo_conv_sound_tm _ _ _ _ ha ha' da) as [ca].
        destruct (fst (snd (stability1 _ _ _ (TypeSym (TypeElCong ca)))) _ _ hb') as [hb''].
        constructor; split; now constructor.
      + econstructor; [constructor|constructor|constructor|now constructor].
    - intros * [wa da] [wx dx] [wy dy]; split.
      + destruct wa as [[ha ha']], wx as [[hx hx']], wy as [[hy hy']].
        destruct (algo_conv_sound_tm _ _ _ _ ha ha' da) as [ca].
        pose proof (c := TypeElCong ca).
        constructor; split; constructor; tea; now eapply wfTermConv.
      + econstructor; [constructor|constructor|constructor|now constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor|constructor].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor|constructor].
    - intros * [wa da] [wb db]; split.
      + destruct wa as [[ha ha']], wb as [[hb hb']].
        constructor; split; now constructor.
      + econstructor; [constructor|constructor|constructor|now constructor].
  Qed.

  #[export, refine] Instance ConvTermIntProperties : ConvTermProperties ai := {}.
  Proof.
    all: unfold_ai.
    - intros * hP [w T d c]; split; [exact w|].
      econstructor; [constructor|constructor|constructor|].
      econstructor; [exact d|exact hP].
    - intros * hA hB hf wf hg wg [_ d]; split.
      1: destruct hf as [hf], hg as [hg]; now constructor.
      econstructor; [constructor|constructor|constructor|].
      constructor; [exact (isWfFun_whnf_int wf)|exact (isWfFun_whnf_int wg)|exact d].
    - intros * wΓ; split; [destruct wΓ as [wΓ]; constructor; split; now constructor|].
      econstructor; [constructor|constructor|constructor|constructor].
    - intros * [w d]; split.
      + destruct w as [[hn hn']]; constructor; split; now constructor.
      + econstructor; [constructor|constructor|constructor|now constructor].
    - intros * hA hB hp wp hq wq [_ d1] [_ d2]; split.
      1: destruct hp as [hp], hq as [hq]; now constructor.
      econstructor; [constructor|constructor|constructor|].
      constructor; [exact (isWfPair_whnf_int wp)|exact (isWfPair_whnf_int wq)
        |exact d1|exact d2].
    - intros * [wA dA] [wx dx]; split.
      + destruct wA as [[hA hA']], wx as [[hx hx']].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [cA].
        destruct (algo_conv_sound_tm _ _ _ _ hx hx' dx) as [cx].
        constructor; split; [now constructor|].
        eapply wfTermConv; [apply wfTermRefl; [exact hA'|now eapply wfTermConv]|].
        apply TypeSym, TypeIdCong; tea.
      + econstructor; [constructor|constructor|constructor|constructor].
  Qed.

End IntermediateConvProperties.
