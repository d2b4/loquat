(** Declarative typing of D2 with bundled algorithmic
    conversion, the tag bni: its typing and conversion have the
    properties that the generic typing interface asks.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    module IntermediateTypingProperties up to ConvNeuIntProperties.

    System: MLTTSigmaId. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, MLTTSigmaId.DeclarativeTyping,
    MLTTSigmaId.DeclarativeInstances, MLTTSigmaId.AlgorithmicJudgments,
    MLTTSigmaId.AlgorithmicInstances,
    MLTTSigmaId.TypingProperties.DeclarativeProperties,
    MLTTSigmaId.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId.TypingProperties.PropertiesDefinition,
    MLTTSigmaId.TypingProperties.SubstConsequences,
    MLTTSigmaId.TypingProperties.Stability,
    MLTTSigmaId.TypingProperties.Boundary,
    MLTTSigmaId.TypingProperties.ConvCtx,
    MLTTSigmaId.TypingProperties.TypeInjectivity,
    MLTTSigmaId.TypingProperties.SubjectReduction,
    MLTTSigmaId.TypingProperties.NeutralConv,
    MLTTSigmaId.TypingProperties.DeclarativeInstance,
    MLTTSigmaId.Algorithmic.BundledInstances,
    MLTTSigmaId.Algorithmic.ConvSoundness,
    MLTTSigmaId.Algorithmic.ConvWeakening,
    MLTTSigmaId.Algorithmic.ConvProperties,
    MLTTSigmaId.Algorithmic.ConvNeuInstance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Stability
  Boundary ConvCtx TypeInjectivity SubjectReduction NeutralConv
  DeclarativeInstance.
From Loquat.MLTTSigmaId.Algorithmic Require Import BundledInstances ConvSoundness
  ConvWeakening ConvProperties ConvNeuInstance.

Import DeclarativeTypingProperties AlgorithmicTypedConvData
  BundledTypingData.

(** ** The intermediate instance *)

Module IntermediateConvProperties.
  Export BundledIntermediateData.
  Import AlgorithmicConvProperties.

  #[export, refine] Instance WfCtxIntProperties : WfContextProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    1-2: now econstructor.
    1-2: gen_typing.
    1-4: intros * [] ; gen_typing.
  Qed.

  #[export, refine] Instance WfTypeBaseIntProperties : WfTypeBaseProperties bni := {}.
  Proof.
    all: unfold_bni ; gen_typing.
  Qed.

  #[export, refine] Instance WfTypeUnivIntProperties : WfTypeUnivProperties bni := {}.
  Proof.
    all: unfold_bni ; gen_typing.
  Qed.

  #[export, refine] Instance WfTypeIntProperties : WfTypeProperties bni := {}.
  Proof.
    all: unfold_bni ; intros ; gen_typing.
  Qed.

  #[export, refine] Instance TypingBaseIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    TypingBaseProperties bni := {}.
  Proof.
    all: unfold_bni.
    1: gen_typing.
    - intros * ? [].
      econstructor ; tea.
      symmetry.
      eapply RedConvTyC, subject_reduction_type ; tea.
    - intros * ? [].
      econstructor ; tea.
      now eapply algo_conv_sound in bun_conv_ty.
  Qed.

  #[export, refine] Instance TypingIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    TypingProperties bni := {}.
  Proof.
    all: unfold_bni ; intros ; gen_typing.
  Qed.

  #[export, refine] Instance TypingUnivIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    TypingUnivProperties bni := {}.
  Proof.
    all: unfold_bni ; intros ; gen_typing.
  Qed.

  #[export, refine] Instance ConvTypeBaseIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvTypeBaseProperties bni := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - intros * ? ?.
      apply convty_wk ; tea.
      now split.
    - intros * [] [] [] ; econstructor.
      1-3: eassumption.
      now eapply algo_conv_ty_expand.
  Qed.

  #[export, refine] Instance ConvTypeUnivIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvTypeUnivProperties bni := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - intros ? ?.
      split.
      2-3: econstructor.
      1-3: assumption.
      do 2 econstructor.
  Qed.

  #[export, refine] Instance ConvTypeIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvTypeProperties bni := {}.
  Proof.
    all: unfold_bni.
    - intros * ?  [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        now eapply algo_conv_sound in bun_conv_ty.
      + now do 2 econstructor.
    - intros * ?  [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        now eapply algo_conv_sound in bun_conv_ty.
      + now do 2 econstructor.
    - intros. gen_typing.
  Qed.

  #[export, refine] Instance ConvTermBaseIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvTermBaseProperties bni := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - gen_typing.
    - intros.
      apply (convtm_wk (ta := bn)) ; tea.
      now econstructor.
    - intros * [] [] _ _ _ _ [].
      econstructor ; tea.
      eapply algo_conv_tm_expand ; tea.
      reflexivity.
  Qed.

  #[export, refine] Instance ConvTermIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvTermProperties bni := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - intros * ? ? ? ? ? ? [].
      split ; tea.
      + gen_typing.
      + boundary.
      + do 2 econstructor ; [| |gen_typing].
        all: eapply isFun_whnf;
          match goal with H : isWfFun _ _ _ ?f |- isFun ?f => destruct H end; constructor;
          match goal with H : [_ |-[bni] ?f ~ ?f : _] |- whne ?f =>
            now destruct H as [?????%algo_conv_wh] end.
    - intros.
      eapply (convtm_zero (ta := bn)).
      now econstructor.
    - intros.
      now eapply (convtm_succ (ta := bn)).
    - intros * ? ? ? ? ? ? [] [].
      split ; tea.
      + gen_typing.
      + econstructor.
        1-3: reflexivity.
        econstructor; [| |gen_typing|gen_typing].
        all: eapply isPair_whnf;
          match goal with H : isWfPair _ _ _ ?f |- isPair ?f => destruct H end; constructor;
          match goal with H : [_ |-[bni] ?f ~ ?f : _] |- whne ?f =>
            now destruct H as [?????%algo_conv_wh] end.
    - intros. gen_typing.
  Qed.

  #[export, refine] Instance ConvTermUnivIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvTermUnivProperties bni := {}.
  Proof.
    all: unfold_bni.
    - intros * ? [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        econstructor.
        now eapply algo_conv_sound in bun_conv_tm.
      + now do 2 econstructor.
    - intros * ? [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        econstructor.
        now eapply algo_conv_sound in bun_conv_tm.
      + now do 2 econstructor.
    - intros.
      eapply (convtm_nat (ta := bn)).
      now econstructor.
    - intros ? HΓ.
      eapply (convtm_empty (ta := bn)).
      now econstructor.
    - intros; gen_typing.
  Qed.

  #[export, refine] Instance ConvNeuBaseIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvNeuBaseProperties bni := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - gen_typing.
    - intros.
      apply convneu_wk ; tea.
      now split.
    - now intros * [?????%algo_conv_wh].
  Qed.

  #[export, refine] Instance ConvNeuIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvNeuProperties bni := {}.
  Proof.
    all: unfold_bni.
    - intros * [? [[? [-> ]]]]%termGen'.
      econstructor.
      + gen_typing.
      + now eexists ; gen_typing.
      + now eexists ; gen_typing.
      + now econstructor.
      + eassumption.
    - intros ; gen_typing.
    - intros ; gen_typing.
    - intros ; gen_typing.
    - intros ; gen_typing.
    - intros ; gen_typing.
  Qed.

  #[export, refine] Instance ConvNeuIdElimIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvNeuIdElimProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    - (* The proof of this case in ConvNeuAlgProperties, since gen_typing fails here. *)
      intros * tyA tyx convA convx convP convhr convy [???? conve conv].
      pose proof convA as ?%bn_conv_sound.
      pose proof convx as ?%bn_conv_sound.
      pose proof convP as ?%bn_conv_sound.
      pose proof convhr as ?%bn_conv_sound.
      pose proof convy as ?%bn_conv_sound.
      econstructor; tea.
      + eexists; econstructor; try boundary.
        apply algo_conv_sound,conv_neu_sound in conve ; tea.
        econstructor; [boundary|]; tea.
      + eexists; econstructor; try boundary.
        * econstructor; tea; boundary.
        * eapply stability; [boundary|].
          eapply idElimMotiveCtxConv; tea.
          1: now eapply ctx_refl.
        * econstructor; [now boundary|].
          eapply typing_subst2; tea.
          cbn ; rewrite 2!wk1_ren_on, 2! shift_one_eq.
          now econstructor.
        * econstructor; tea; boundary.
        * apply algo_conv_sound,conv_neu_sound in conve ; tea.
          econstructor; [boundary|]; tea.
          etransitivity; tea.
          econstructor; tea.
      + destruct convA, convx, convP, convhr, convy.
        pose proof conv as [?[?[?[[]]]]]%red_compl_id_r.
        econstructor; tea.
        econstructor; constructor + tea.
      + eapply TypeRefl; refold; eapply typing_subst2; tea.
        all: try boundary.
        cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
        apply algo_conv_sound,conv_neu_sound in conve ; tea.
        econstructor; [boundary|]; tea.
  Qed.

End IntermediateConvProperties.
