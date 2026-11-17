(** Bundled algorithmic conversion of neutrals of the MLTT core has the
    properties that the generic typing interface asks of neutral
    conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvInstances.v at commit 9ca549d, its
    module AlgorithmicConvProperties from ConvNeuAlgProperties, without
    the cases of projections and J.

    System: MLTT. Layer: algorithms.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition WeakDeclarativeInstance
  Boundary ConvCtx TypeInjectivity NeutralConv DeclarativeInstance.
From Loquat.MLTT.Algorithmic Require Import BundledInstances ConvSoundness
  TypingSoundness ConvWeakening ConvProperties ConvConvAlgo ConvSymmetry
  ConvTransitivity ConvInstances.
From Loquat.LibLogRel Require SubstStability SubstSingle.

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
      2: now eapply SubstStability.ctx_refl.
      econstructor ; tea.
      etransitivity ; tea.
      now symmetry.
    - red. intros_bn.
      + eapply algo_conv_trans ; tea.
        * now constructor.
        * now apply SubstStability.ctx_refl.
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
    ConvNeuProperties (ta := bn) := {}.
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
          now eapply SubstStability.ctx_refl.
      + SubstSingle.eapply_typing_subst1 de ; tea.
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
          SubstSingle.eapply_typing_subst1 de ; tea.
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
        SubstSingle.eapply_typing_subst1 de ; tea.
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
        SubstSingle.eapply_typing_subst1 de ; tea.
        eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
        eapply boundary in Hconv as [].
        now econstructor.
  Qed.

End AlgorithmicConvProperties.
