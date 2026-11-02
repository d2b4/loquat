(** The conversions of D3's intermediate tag ai have the properties
    that the generic typing interface asks: conversion of types and of
    terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    instances ConvTypeAlgProperties, ConvTermAlgProperties and their
    intermediate counterparts, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvInstances and
    MLTTSigmaId.Algorithmic.IntermediateConv. D3 proves each field once,
    at ai, and reads the declarative facts off [inhabited] statements.
    The fields of universes, decodings and codes are written here.

    System: MLTTUniverses. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTUniverses.Syntax.All,
    MLTTUniverses.GenericAll, MLTTUniverses.DeclarativeTyping,
    MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.AlgorithmicJudgments,
    MLTTUniverses.AlgorithmicInstances,
    MLTTUniverses.TypingProperties.DeclarativeProperties,
    MLTTUniverses.TypingProperties.DeclarativeBoundaries,
    MLTTUniverses.TypingProperties.Stability,
    MLTTUniverses.TypingProperties.ConvCtx,
    MLTTUniverses.Algorithmic.ConvProperties,
    MLTTUniverses.Algorithmic.ConvWeakening,
    MLTTUniverses.Algorithmic.ConvSoundness,
    MLTTUniverses.Algorithmic.ConvConvBasics,
    MLTTUniverses.Algorithmic.ConvSymmetry,
    MLTTUniverses.Algorithmic.ConvTransitivity,
    MLTTUniverses.Algorithmic.IntermediateData.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries Stability ConvCtx.
From Loquat.MLTTUniverses.Algorithmic Require Import ConvProperties ConvWeakening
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
