(** Bundled algorithmic conversion of neutrals of D2-W has the
    properties that the generic typing interface asks of neutral
    conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    module AlgorithmicConvProperties from ConvNeuAlgProperties. The
    cases of J, whose parameters and last argument are compared by
    conversion, and of tIdElimComp are written here.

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
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConv,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.Algorithmic.BundledInstances,
    MLTTSigmaId_WeakJ.Algorithmic.ConvSoundness,
    MLTTSigmaId_WeakJ.Algorithmic.TypingSoundness,
    MLTTSigmaId_WeakJ.Algorithmic.ConvWeakening,
    MLTTSigmaId_WeakJ.Algorithmic.ConvProperties,
    MLTTSigmaId_WeakJ.Algorithmic.ConvConvAlgo,
    MLTTSigmaId_WeakJ.Algorithmic.ConvSymmetry,
    MLTTSigmaId_WeakJ.Algorithmic.ConvTransitivity,
    MLTTSigmaId_WeakJ.Algorithmic.ConvInstances.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Stability
  Boundary ConvCtx TypeInjectivity NeutralConv DeclarativeInstance.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import BundledInstances ConvSoundness
  TypingSoundness ConvWeakening ConvProperties ConvConvAlgo ConvSymmetry
  ConvTransitivity ConvInstances.

Import DeclarativeTypingProperties AlgorithmicTypedConvData
  BundledTypingData.

(** ** Instances *)

Module AlgorithmicConvProperties.
  Export AlgorithmicConvTmProperties.

  #[local] Ltac intros_bn :=
    intros ;
    repeat match goal with | H : context [bn] |- _ => destruct H end ;
    econstructor ; try assumption.

  #[export, refine] Instance ConvNeuBaseAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvNeuBaseProperties bn := {}.
  Proof.
    1: split.
    - intros ? ? [].
      assert ([Γ |-[bn] x ~ y ▹ bun_conv_ne_conv_ty]) as Hconv.
      {
        now econstructor.
      }
      eapply algo_conv_sym in Hconv as [? []].
      2: now eapply ctx_refl.
      econstructor ; tea.
      etransitivity ; tea.
      now symmetry.
    - red. intros_bn.
      + eapply algo_conv_trans ; tea.
        * now constructor.
        * now apply ctx_refl.
      + eassumption.
    - intros_bn.
      1: eassumption.
      etransitivity ; tea.
      now eapply algo_conv_sound in bun_conv_ty.
    - intros_bn.
      + destruct bun_conv_ne_conv_l.
        eexists.
        gen_typing.
      + destruct bun_conv_ne_conv_r.
        eexists.
        gen_typing.
      + now apply algo_conv_wk.
      + now apply typing_wk.
    - now intros * [?????%algo_conv_wh].
  Qed.

  #[export, refine] Instance ConvNeuAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvNeuProperties bn := {}.
  Proof.
    - intros * [? ? Hty].
      inversion Hty ; subst ; clear Hty.
      econstructor.
      + assumption.
      + eexists. now econstructor.
      + eexists. now econstructor.
      + now econstructor.
      + eassumption.
    - intros *
        [? ? ? ? Hf (?&?&[])%red_compl_prod_r]
        [? ? ? ? Ht].
      econstructor ; tea.
      + eapply algo_conv_sound,conv_neu_sound in Hf ; tea.
        eapply boundary in Hf as [_ Hf _].
        eexists ; econstructor.
        * econstructor ; tea.
          now eapply RedConvTyC.
        * now econstructor.
      + eapply algo_conv_sound,conv_neu_sound in Hf as Hg ; tea.
        eapply boundary in Hg as [_ _ Hg].
        eexists ; econstructor.
        * econstructor ; tea.
          now eapply RedConvTyC.
        * now econstructor.
      + econstructor.
        * econstructor ; tea.
          2: econstructor.
          now eapply redty_red.
        * eapply algo_conv_conv ; tea.
          now eapply ctx_refl.
      + eapply typing_subst1 ; tea.
        econstructor.
        eassumption.
    - intros_bn.
      + eexists.
        econstructor ; tea.
        eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
        eapply boundary in Hconv as [].
        now econstructor.
      + eexists.
        econstructor ; tea.
        * econstructor ; tea.
          eapply typing_subst1 ; tea.
          2: now eapply algo_conv_sound in bun_conv_ty.
          now do 2 econstructor.
        * econstructor ; tea.
          eapply elimSuccHypTy_conv ; tea.
          now eapply algo_conv_sound in bun_conv_ty.
        * eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
          eapply boundary in Hconv as [].
          now econstructor.
      + econstructor ; tea.
        econstructor ; tea.
        2: now econstructor.
        now eapply redty_red, red_compl_nat_r.
      + econstructor.
        eapply typing_subst1 ; tea.
        eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
        eapply boundary in Hconv as [].
        now econstructor.
    - intros_bn.
      + eexists.
        econstructor ; tea.
        eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
        eapply boundary in Hconv as [].
        now econstructor.
      + eexists.
        econstructor ; tea.
        eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
        eapply boundary in Hconv as [].
        now econstructor.
      + econstructor ; tea.
        econstructor ; tea.
        2: now econstructor.
        now eapply redty_red, red_compl_empty_r.
      + econstructor.
        eapply typing_subst1 ; tea.
        eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
        eapply boundary in Hconv as [].
        now econstructor.
  - intros * [].
    pose proof bun_conv_ne_conv_conv as [?[?[]]]%red_compl_sig_r.
    econstructor; tea.
    + eexists.
      econstructor; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + eexists.
      econstructor; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + do 2 econstructor; tea.
      2: constructor.
      now eapply redty_red.
  - intros * [].
    pose proof bun_conv_ne_conv_conv as [?[?[]]]%red_compl_sig_r.
    econstructor; tea.
    + eexists.
      econstructor; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + eexists.
      econstructor; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + do 2 econstructor; tea.
      2: constructor.
      now eapply redty_red.
    + eapply typing_subst1 ; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      econstructor; eapply lrefl.
      eapply TermConv; tea; refold.
      etransitivity; tea.
      symmetry; econstructor; tea.
      boundary.
  Qed.

  #[export, refine] Instance ConvNeuIdElimAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    ConvNeuIdElimProperties (ta := bn) := {}.
  Proof.
  - intros * tyA tyx convA convx convP convhr convy conve.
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

End AlgorithmicConvProperties.
