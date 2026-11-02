(** Bundled algorithmic typing of D2, the tag bn: its
    contexts, types and typing have the properties that the generic
    typing interface asks, given that declarative conversion implies
    algorithmic conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/AlgorithmicTypingProperties.v at commit
    9ca549d, its module AlgorithmicTypingProperties up to
    TypingAlgProperties, with the Σ and identity cases.

    System: MLTTSigmaId. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, MLTTSigmaId.DeclarativeTyping,
    MLTTSigmaId.DeclarativeInstances, MLTTSigmaId.AlgorithmicJudgments,
    MLTTSigmaId.AlgorithmicInstances,
    MLTTSigmaId.TypingProperties.DeclarativeProperties,
    MLTTSigmaId.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId.TypingProperties.PropertiesDefinition,
    MLTTSigmaId.TypingProperties.SubstConsequences,
    MLTTSigmaId.TypingProperties.Boundary,
    MLTTSigmaId.TypingProperties.TypeInjectivity,
    MLTTSigmaId.TypingProperties.SubjectReduction,
    MLTTSigmaId.TypingProperties.DeclarativeInstance,
    MLTTSigmaId.Algorithmic.BundledInstances,
    MLTTSigmaId.Algorithmic.ConvSoundness,
    MLTTSigmaId.Algorithmic.TypingSoundness,
    MLTTSigmaId.Algorithmic.ConvWeakening,
    MLTTSigmaId.Algorithmic.ConvNeuInstance,
    MLTTSigmaId.Algorithmic.TypingWeakening,
    MLTTSigmaId.Algorithmic.TypingShapes.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Boundary
  TypeInjectivity SubjectReduction DeclarativeInstance.
From Loquat.MLTTSigmaId.Algorithmic Require Import BundledInstances
  ConvSoundness TypingSoundness ConvWeakening ConvNeuInstance TypingWeakening
  TypingShapes.

(** ** The algorithmic instance *)

(** With completeness of algorithmic conversion, given here as the
    hypothesis [ConvImplies de al], the fully algorithmic bundle is an
    instance. *)

Module AlgorithmicTypingTyProperties.
  Import AlgorithmicTypedConvData DeclarativeTypingProperties.
  Export BundledTypingData AlgorithmicConvProperties.

  #[local] Ltac intros_bn :=
    intros ;
    repeat match goal with | H : context [bn] |- _ => destruct H end ;
    econstructor ; try assumption.

  #[export, refine] Instance WfCtxAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} :
    WfContextProperties (ta := bn) := {}.
  Proof.
    1-8: intros_bn.
    - now do 2 constructor.
    - constructor ; tea.
      now apply algo_typing_sound.
  Qed.

  #[export, refine] Instance WfTypeBaseAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!ConvImplies de al}:
    WfTypeBaseProperties bn := {}.
  Proof.
    intros_bn; eapply algo_typing_wk ; tea ; intros ; now eapply algo_conv_wk.
  Qed.

  #[export, refine] Instance WfTypeUnivAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!ConvImplies de al}:
    WfTypeUnivProperties bn := {}.
  Proof.
    1: intros_bn; now econstructor.
    1: intros; now eapply algo_typing_small_large.
  Qed.

  #[export, refine] Instance WfTypeAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!ConvImplies de al}:
    WfTypeProperties bn := {}.
  Proof.
    1-2: intros_bn; now econstructor.
    intros_bn; econstructor; tea; econstructor ; tea; now eapply ty_conv_compl.
  Qed.

  #[export, refine] Instance TypingBaseAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!ConvImplies de al}:
    TypingBaseProperties bn := {}.
  Proof.
    - intros_bn.
      + now eapply algo_typing_wk; tea ; intros ; now eapply algo_conv_wk.
      + gen_typing.
    - intros_bn.
      1: eassumption.
      etransitivity ; tea.
      symmetry.
      eapply RedConvTyC, subject_reduction_type ; tea.
      now eapply algo_typing_sound.
    - intros_bn.
      1: eassumption.
      etransitivity ; tea.
      now eapply algo_conv_sound in bun_conv_ty.
  Qed.

  #[export, refine] Instance TypingAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!ConvImplies de al}:
    TypingProperties bn := {}.
  Proof.
    - intros_bn.
      + now econstructor.
      + constructor.
        now eapply in_ctx_wf.
    - intros_bn.
      + now econstructor.
      + econstructor ; tea.
        2: econstructor.
        all: boundary.
    - intros * [? ? ? (?&?&[])%red_compl_prod_r] [].
      esplit ; tea.
      + do 2 econstructor ; tea.
        1: now eapply (redty_red (ta := de)).
        1: constructor.
        eapply ty_conv_compl.
        now etransitivity.
      + eapply typing_subst1 ; tea.
        econstructor.
        now eapply inf_conv_decl.
    - intros_bn.
      1: now econstructor.
      now do 2 econstructor.
    - intros_bn.
      + do 2 econstructor ; tea.
        2: now constructor.
        now eapply (redty_red (ta := de)), red_compl_nat_r.
      + now do 2 econstructor.
    - intros_bn.
      1: econstructor ; tea.
      + econstructor ; tea.
        2: now constructor.
        now eapply (redty_red (ta := de)), red_compl_nat_r.
      + econstructor ; tea.
        now eapply ty_conv_compl.
      + econstructor ; tea.
        now eapply ty_conv_compl.
      + econstructor.
        eapply typing_subst1.
        1: eauto using inf_conv_decl.
        now eapply algo_typing_sound.
    - intros_bn.
      1: econstructor ; tea.
      + econstructor ; tea.
        2: now constructor.
        now eapply (redty_red (ta := de)), red_compl_empty_r.
      + econstructor.
        eapply typing_subst1.
        1: eauto using inf_conv_decl.
        now eapply algo_typing_sound.
    - intros_bn.
      1: do 2 (econstructor; tea); now eapply ty_conv_compl.
      econstructor.
      2,3: eapply TypeRefl; refold.
      1,2: boundary.
      now eapply algo_typing_sound.
    - intros * [].
      pose proof bun_inf_conv_conv as [?[?[]]]%red_compl_sig_r .
      econstructor; tea.
      do 2 econstructor; tea.
      2: constructor.
      now eapply (redty_red (ta:=de)).
    - intros * [].
      pose proof bun_inf_conv_conv as [?[?[]]]%red_compl_sig_r .
      econstructor; tea.
      1: do 2 econstructor; tea; [now eapply (redty_red (ta:=de))|constructor].
      eapply typing_subst1; tea.
      eapply TermConv; refold ; [|now symmetry].
      econstructor. eapply TermRefl.
      now eapply inf_conv_decl.
    - intros * tyA tyx.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tyx as ?%bn_typing_sound.
      destruct tyA, tyx.
      do 3 (econstructor; tea); now eapply ty_conv_compl.
    - intros * tyA tyx tyP tyhr tyy tye.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tyx as ?%bn_typing_sound.
      pose proof tyP as ?%bn_alg_typing_sound.
      pose proof tyhr as ?%bn_typing_sound.
      pose proof tyy as ?%bn_typing_sound.
      pose proof tye as ?%bn_typing_sound.
      destruct tyA, tyx, tyP, tyhr, tyy, tye.
      econstructor; tea.
      + econstructor; tea; econstructor; tea.
        all: now eapply ty_conv_compl.
      + econstructor; eapply typing_subst2; tea.
        cbn; now rewrite 2!wk1_ren_on, 2!shift_one_eq.
  Qed.

  #[export, refine] Instance TypingUnivAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!ConvImplies de al}:
    TypingUnivProperties bn := {}.
  Proof.
    - intros_bn.
      + do 2 econstructor ; tea.
        all: try constructor.
        all: now eapply (redty_red (ta := de)), red_compl_univ_r.
      + now do 2 econstructor.
    - intros_bn.
      1: now econstructor.
      now do 2 econstructor.
    - intros_bn.
      1: econstructor.
      gen_typing.
    - intros_bn.
      1: do 2 econstructor; tea ; try constructor.
      1,2: now eapply (redty_red (ta:=de)), red_compl_univ_r.
      gen_typing.
    - intros_bn.
      + econstructor; tea.
        2,3: econstructor ; tea; now eapply ty_conv_compl.
        econstructor; tea; [now eapply red_compl_univ_r|constructor].
      + now do 2 econstructor.
  Qed.

End AlgorithmicTypingTyProperties.
