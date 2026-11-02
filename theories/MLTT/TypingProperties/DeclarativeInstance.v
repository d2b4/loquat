(** Declarative typing of the MLTT core, with its inductive neutral
    conversion, is an instance of the generic typing interface, given
    stability under substitution and injectivity of type constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NeutralConvProperties.v at commit
    9ca549d, its module DeclarativeTypingProperties, without the Σ case.
    The fields of conversion of terms that do not mention neutral
    conversion are proved as in WeakDeclarativeInstance.v.

    System: MLTT. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.DeclarativeInduction,
    MLTT.TypingProperties.DeclarativeProperties,
    MLTT.TypingProperties.DeclarativeBoundaries,
    MLTT.TypingProperties.WeakDeclarativeInstance,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.ConvCtx, MLTT.TypingProperties.NeutralConv,
    MLTT.TypingProperties.NeutralConvPER, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance PropertiesDefinition ConvCtx
  NeutralConv NeutralConvPER.

Set Printing Primitive Projection Parameters.

Module DeclarativeTypingProperties.
  Export DeclarativeTypingData.

  Import WeakDeclarativeTypingProperties.

  #[export] Existing Instance WfCtxDeclProperties.
  #[export] Existing Instance WfTypeBaseDeclProperties.
  #[export] Existing Instance WfTypeUnivDeclProperties.
  #[export] Existing Instance WfTypeDeclProperties.
  #[export] Existing Instance TypingBaseDeclProperties.
  #[export] Existing Instance TypingDeclProperties.
  #[export] Existing Instance ConvTypeBaseDeclProperties.
  #[export] Existing Instance ConvTypeUnivDeclProperties.
  #[export] Existing Instance ConvTypeDeclProperties.
  #[export] Existing Instance RedTermDeclProperties.
  #[export] Existing Instance RedTypeDeclProperties.

  #[export, refine] Instance ConvTermBaseDeclProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de}
    : ConvTermBaseProperties de := {}.
  Proof.
  - intros.
    now econstructor.
  - intros.
    now eapply typing_wk.
  - intros.
    econstructor; [|tea].
    eapply TermTrans ; [eapply TermTrans |..].
    2: eassumption.
    2: eapply TermSym.
    all: now eapply RedConvTeC.
  Qed.

  #[export, refine] Instance ConvTermDeclProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de}
    : ConvTermProperties (ta := de) := {}.
  Proof.
  - intros.
    now apply conv_neu_sound.
  - intros.
    now econstructor.
  - intros.
    eapply TermTrans; [|now eapply TermFunEta].
    eapply TermTrans; [now eapply TermSym, TermFunEta|].
    constructor; tea.
    all: now econstructor.
  - now do 2 econstructor.
  - now do 2 econstructor.
  - now econstructor.
  - now do 2 econstructor.
  Qed.

  #[export, refine] Instance ConvNeuBaseDeclProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de} :
    ConvNeuBaseProperties de := {}.
  Proof.
    all: try solve [now econstructor].
    - split; red.
      + eauto using conv_neu_sym.
      + eauto using conv_neu_trans.
    - intros.
      eauto using conv_neu_wk.
    - now intros * ?%conv_neu_ne.
  Qed.

  #[export, refine] Instance ConvNeuDeclProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de} :
    ConvNeuProperties (ta := de) := {}.
  Proof.
    all: try solve [now econstructor].
    - intros * H.
      eapply termGen' in H as [? [[? [->]]]].
      eapply neuConvConv ; tea.
      now econstructor.
  Qed.

  #[export] Instance DeclarativeTypingProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de} :
    GenericTypingProperties de _ _ _ _ _ _ _ _ := {}.

End DeclarativeTypingProperties.
