(** Declarative typing of D2-W, with its inductive neutral conversion, is
    an instance of the generic typing interface, given stability under
    substitution and injectivity of type constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NeutralConvProperties.v at commit
    9ca549d, its module DeclarativeTypingProperties. The fields of
    conversion of terms that do not mention neutral conversion are
    proved as in WeakDeclarativeInstance.v.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.ConvCtx,
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConv,
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConvPER, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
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
  #[export] Existing Instance TypingUnivDeclProperties.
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
    : ConvTermProperties de := {}.
  Proof.
  - intros.
    now apply conv_neu_sound.
  - intros.
    now econstructor.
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
  - intros.
    eapply TermTrans; [|now constructor].
    eapply TermTrans; [eapply TermSym; now constructor|].
    constructor; tea; now apply TypeRefl.
  - now do 2 econstructor.
  - now econstructor.
  - now econstructor.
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
    ConvNeuProperties de := {}.
  Proof.
    all: try solve [now econstructor].
    - intros * H.
      eapply termGen' in H as [? [[? [->]]]].
      eapply neuConvConv ; tea.
      now econstructor.
  Qed.

  #[export, refine] Instance ConvNeuIdElimDeclProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de} :
    ConvNeuIdElimProperties (ta := de) := {}.
  Proof.
    all: now econstructor.
  Qed.

  #[export] Instance DeclarativeTypingProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de} :
    GenericTypingProperties de _ _ _ _ _ _ _ _ := {}.

End DeclarativeTypingProperties.
