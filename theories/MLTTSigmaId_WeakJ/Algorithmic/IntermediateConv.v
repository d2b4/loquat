(** Declarative typing of D2-W with bundled algorithmic
    conversion, the tag bni: its typing and conversion have the
    properties that the generic typing interface asks.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    module IntermediateTypingProperties up to ConvNeuIntProperties. The
    cases of J and tIdElimComp in neutral conversion, and the instance
    TypingIdElimCompIntProperties, are written here.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.AlgorithmicJudgments,
    MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.SubstConsequences,
    MLTTSigmaId_WeakJ.TypingProperties.Stability,
    MLTTSigmaId_WeakJ.TypingProperties.Boundary,
    MLTTSigmaId_WeakJ.TypingProperties.ConvCtx,
    MLTTSigmaId_WeakJ.TypingProperties.TypeInjectivity,
    MLTTSigmaId_WeakJ.TypingProperties.SubjectReduction,
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConv,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.Algorithmic.BundledInstances,
    MLTTSigmaId_WeakJ.Algorithmic.ConvSoundness,
    MLTTSigmaId_WeakJ.Algorithmic.ConvWeakening,
    MLTTSigmaId_WeakJ.Algorithmic.ConvProperties,
    MLTTSigmaId_WeakJ.Algorithmic.ConvNeuInstance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Stability
  Boundary ConvCtx TypeInjectivity SubjectReduction NeutralConv
  DeclarativeInstance.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import BundledInstances ConvSoundness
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

  #[export, refine] Instance TypingIdElimCompIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    TypingIdElimCompProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    all: gen_typing.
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
    - (* As in ConvNeuAlgProperties. *)
      intros * tyA tyx convA convx convP convhr convy conve.
      pose proof convA as ?%bn_conv_sound.
      pose proof convx as ?%bn_conv_sound.
      pose proof convP as ?%bn_conv_sound.
      pose proof convhr as ?%bn_conv_sound.
      pose proof convy as ?%bn_conv_sound.
      pose proof conve as ?%bn_conv_sound.
      assert [Γ |-[de] tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]] as Hconv.
      { destruct convA, convx; now econstructor. }
      destruct convA, convx, convP, convhr, convy, conve.
      econstructor 1 with (bun_conv_ne_conv_ty := P[e .: y..]); tea.
      1,2: eexists; boundary.
      1: now econstructor.
      eapply TypeRefl; now eapply boundary in Hconv as [].
    - intros * tyA tyx convA convx convP convhr.
      pose proof convA as ?%bn_conv_sound.
      pose proof convx as ?%bn_conv_sound.
      pose proof convP as ?%bn_conv_sound.
      pose proof convhr as ?%bn_conv_sound.
      assert [Γ |-[de] tIdElimComp A x P hr ≅ tIdElimComp A' x' P' hr' :
        tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr] as Hconv.
      { destruct convA, convx; now econstructor. }
      destruct convA, convx, convP, convhr.
      econstructor 1 with (bun_conv_ne_conv_ty :=
        tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr); tea.
      1,2: eexists; boundary.
      1: now econstructor.
      eapply TypeRefl; now eapply boundary in Hconv as [].
  Qed.

End IntermediateConvProperties.
