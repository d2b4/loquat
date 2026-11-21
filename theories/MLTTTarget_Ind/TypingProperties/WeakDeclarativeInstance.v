(** Declarative typing of D5-Ind, with the weak notion of neutral
    conversion, is an instance of the generic typing interface, for a
    signature whose declarations are scoped. D5's
    (MLTTTarget/TypingProperties/WeakDeclarativeInstance.v), over a
    signature, with the neutral conversion of a family's eliminator and
    its reduction along its scrutinee; the families' rules and
    congruences are DeclarativeFamilyInstances.v's instances.

    After the module, as in D5, the instance of LibLogRel's
    SubstProperties.SubstBaseProperties at the declarative rules.

    Source: Adapted from D5's WeakDeclarativeInstance.v, itself adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d.
    The instances of the eliminator, after D5's of the booleans, are
    written here.

    System: MLTTTarget_Ind. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import GenericTyping GenericTypingProperties
  GenericTypingBundle DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget_Ind Require Import DeclarativeFamilyInstances.
From Loquat.MLTTTarget_Ind.TypingProperties Require Import WeakeningCasesFamily
  DeclarativeProperties DeclarativeBoundaries.
From Loquat.LibLogRel Require Import SubstProperties.

Module WeakDeclarativeTypingProperties.
  Export DeclarativeTypingData.

  Import WeakDeclarativeTypingData.

  Section Instances.
  Context {Σ : Signature} {HΣ : SignatureScoped}.

  #[export, refine] Instance WfCtxDeclProperties : WfContextProperties (ta := de) := {}.
  Proof.
    1-2: now constructor.
    all: boundary.
  Qed.

  #[export, refine] Instance WfTypeBaseDeclProperties : WfTypeBaseProperties de := {}.
  Proof.
    intros.
    now eapply typing_wk.
  Qed.

  #[export, refine] Instance WfTypeLevelDeclProperties : WfTypeLevelProperties de := {}.
  Proof.
    all: now econstructor.
  Qed.

  #[export, refine] Instance WfTypeSumDeclProperties : WfTypeSumProperties de := {}.
  Proof.
    all: now econstructor.
  Qed.

  #[export, refine] Instance WfTypeDeclProperties : WfTypeProperties de := {}.
  Proof.
    all: now econstructor.
  Qed.

  #[export, refine] Instance TypingBaseDeclProperties : TypingBaseProperties de := {}.
  Proof.
    all: try (intros; now econstructor).
    - intros.
      now eapply typing_wk.
    - intros.
      econstructor ; tea.
      now apply TypeSym, RedConvTyC.
  Qed.

  #[export, refine] Instance TypingLevelDeclProperties : TypingLevelProperties de := {}.
  Proof.
    all: intros; now econstructor.
  Qed.

  #[export, refine] Instance TypingSumDeclProperties : TypingSumProperties de := {}.
  Proof.
    all: intros; now econstructor.
  Qed.

  #[export, refine] Instance TypingDeclProperties : TypingProperties de := {}.
  Proof.
    all: intros; now econstructor.
  Qed.

  #[export, refine] Instance ConvTypeLevelDeclProperties : ConvTypeLevelProperties de := {}.
  Proof.
  - now econstructor.
  - econstructor.
    now econstructor.
  - econstructor.
    now econstructor.
  - econstructor.
    now econstructor.
  Qed.

  #[export, refine] Instance ConvTypeSumDeclProperties : ConvTypeSumProperties de := {}.
  Proof.
  - econstructor.
    now econstructor.
  - econstructor.
    now econstructor.
  - now econstructor.
  Qed.

  #[export, refine] Instance ConvTypeDeclProperties : ConvTypeProperties de := {}.
  Proof.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  Qed.

  #[export, refine] Instance ConvTypeBaseDeclProperties : ConvTypeBaseProperties de := {}.
  Proof.
  - intros.
    constructor ; red ; intros.
    all: now econstructor.
  - intros.
    now apply typing_wk.
  - intros.
    eapply TypeTrans ; [eapply TypeTrans | ..].
    2: eassumption.
    2: eapply TypeSym.
    all: now eapply RedConvTyC.
  Qed.

  #[export, refine] Instance ConvTermBaseDeclProperties : ConvTermBaseProperties de := {}.
  Proof.
  - intros.
    constructor ; red ; intros.
    all: now econstructor.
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

  #[export, refine] Instance ConvTermLevelDeclProperties : ConvTermLevelProperties de := {}.
  Proof.
  - now do 2 econstructor.
  - now do 2 econstructor.
  - now do 2 econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  Qed.

  #[export, refine] Instance ConvTermSumDeclProperties : ConvTermSumProperties de := {}.
  Proof.
  - intros; now econstructor.
  - now do 2 econstructor.
  - now do 2 econstructor.
  - intros; now econstructor.
  - intros; now econstructor.
  - now do 2 econstructor.
  - now do 2 econstructor.
  - now econstructor.
  Qed.

  #[export, refine] Instance ConvTermDeclProperties : ConvTermProperties de := {}.
  Proof.
  - intros * ? H; apply H.
  - intros.
    eapply TermTrans; [|now eapply TermFunEta].
    eapply TermTrans; [now eapply TermSym, TermFunEta|].
    constructor; tea.
    all: now econstructor.
  - now do 2 econstructor.
  - now econstructor.
  - intros.
    eapply TermTrans; [|now constructor].
    eapply TermTrans; [eapply TermSym; now constructor|].
    constructor; tea; now apply TypeRefl.
  - now econstructor.
  Qed.

  #[export, refine] Instance ConvNeuBaseDeclProperties : ConvNeuBaseProperties de := {}.
  Proof.
  - split; red.
    + intros ?? []; split; tea; now econstructor.
    + intros ??? [] []; split; tea; now econstructor.
  - intros ????? [] ?; split; tea; now econstructor.
  - intros ??????? []; split.
    + now eapply whne_ren.
    + now eapply whne_ren.
    + now eapply typing_wk.
  - now intros ???? [].
  Qed.

  #[export, refine] Instance ConvNeuDeclProperties : ConvNeuProperties de := {}.
  Proof.
  - intros ???; split; now econstructor.
  - intros ??????? [] ?; split; now econstructor.
  - intros ???????????? []; split; now econstructor.
  - intros ?????? []; split; now econstructor.
  - intros ????? []; split; now econstructor.
  - intros ????? []; split; now econstructor.
  Qed.

  #[export, refine] Instance ConvNeuLevelDeclProperties : ConvNeuLevelProperties de := {}.
  Proof.
  - intros * ??????? []; split; now econstructor.
  - intros * []; split; now econstructor.
  Qed.

  #[export, refine] Instance ConvNeuSumDeclProperties : ConvNeuSumProperties de := {}.
  Proof.
  - intros * ??? []; split; now econstructor.
  - intros * ??????? []; split; now econstructor.
  Qed.

  #[export, refine] Instance RedTermBaseDeclProperties : RedTermBaseProperties de := {}.
  Proof.
  - intros.
    now eapply redtmdecl_wk.
  - intros; now eapply redtmdecl_red.
  - intros. now eapply boundary_red_tm_l.
  - intros; now eapply redtmdecl_conv.
  - intros; split.
    + assumption.
    + reflexivity.
    + now econstructor.
  Qed.

  #[export, refine] Instance RedTermDeclProperties : RedTermProperties de := {}.
  Proof.
  - intros; split.
    + repeat (econstructor; tea).
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + repeat (econstructor; tea).
      now eapply boundary_tm_ctx.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + repeat (econstructor; tea).
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; now eapply redtmdecl_app.
  - intros * ??? []; split.
    + repeat (constructor; tea).
    + now eapply redalg_natElim.
    + constructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros * ? []; split.
    + repeat (constructor; tea).
    + now eapply redalg_natEmpty.
    + constructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros; split; refold.
    + econstructor; now constructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros * [? r ?]; split; refold.
    + now econstructor.
    + now apply redalg_fst.
    + now econstructor.
  - intros; split; refold.
    + econstructor; now constructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros * [? r ?]; split; refold.
    + now econstructor.
    + now apply redalg_snd.
    + now econstructor.
  Qed.

  #[export, refine] Instance RedTermLevelDeclProperties : RedTermLevelProperties de := {}.
  Proof.
  - intros **; split; refold.
    + econstructor; tea.
      econstructor.
      1: econstructor; tea; now econstructor.
      econstructor.
      1: now econstructor.
      1,2: econstructor; tea.
      1: now econstructor.
      eapply TermTrans; tea; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros * ????? []; split; refold.
    + now econstructor.
    + now eapply redalg_idElim.
    + econstructor; tea; now (eapply TypeRefl + eapply TermRefl).
  - intros * [? r ?]; split; refold.
    + now econstructor.
    + now apply redalg_lift.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  Qed.

  #[export, refine] Instance RedTermSumDeclProperties : RedTermSumProperties de := {}.
  Proof.
  - intros; split.
    + econstructor; tea.
      econstructor; now eapply boundary_tm_ctx.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; tea.
      econstructor; now eapply boundary_tm_ctx.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros * ??? []; split.
    + repeat (constructor; tea).
    + now eapply redalg_boolElim.
    + constructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros; split.
    + eapply wfTermSumElim; tea.
      eapply wfTermConv.
      * eapply wfTermInl; tea.
        eapply wfTermConv; tea.
      * eapply TypeSumCong; now eapply TypeSym.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + eapply wfTermSumElim; tea.
      eapply wfTermConv.
      * eapply wfTermInr; tea.
        eapply wfTermConv; tea.
      * eapply TypeSumCong; now eapply TypeSym.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros * ????? []; split; refold.
    + now econstructor.
    + now eapply redalg_sumElim.
    + econstructor; tea; now (eapply TypeRefl + eapply TermRefl).
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  Qed.

  #[export, refine] Instance RedTypeDeclProperties : RedTypeProperties de := {}.
  Proof.
  - intros.
    now eapply redtydecl_wk.
  - intros; now eapply redtydecl_red.
  - intros. now eapply boundary_red_ty_l.
  - intros; split.
    + assumption.
    + reflexivity.
    + now econstructor.
  Qed.

  #[export, refine] Instance RedTypeElDeclProperties : RedTypeElProperties de := {}.
  Proof.
  - intros.
    now eapply redtydecl_el.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; now constructor.
    + now econstructor.
  Qed.

  #[export, refine] Instance RedTypeElSumDeclProperties : RedTypeElSumProperties de := {}.
  Proof.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros; split.
    + econstructor; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  Qed.

  #[export, refine] Instance ConvNeuElimDeclProperties : ConvNeuElimProperties (ta := de) := {}.
  Proof.
    intros * HD Hps HP Hl Hl' Hb His []; split.
    - now constructor.
    - now constructor.
    - eapply TermElimCong; eauto using tele_conv_decl.
  Qed.

  #[export, refine] Instance RedTermElimDeclProperties : RedTermElimProperties (ta := de) := {}.
  Proof.
    intros * HD Hps HP Hl Hb His []; split.
    - eapply wfTermElim; eauto using tele_ty_typing.
    - now apply redalg_elim.
    - eapply TermElimCong; eauto using tele_conv_decl.
      + apply tele_conv_decl, tele_ty_conv_refl; [intros; now apply TermRefl|exact Hps].
      + now apply TermRefl.
      + intros; now apply TermRefl, Hb.
      + apply tele_conv_decl, tele_ty_conv_refl; [intros; now apply TermRefl|exact His].
  Qed.

  End Instances.

  #[export] Instance DeclarativeTypingProperties {Σ : Signature} {HΣ : SignatureScoped} :
    GenericTypingProperties de _ _ _ _ _ _ _ _ := {}.

End WeakDeclarativeTypingProperties.

Import WeakDeclarativeTypingProperties.

(** The library's basic hypotheses (LibLogRel's SubstProperties) at
    the declarative rules. *)
#[export] Instance SubstBaseProperties_de {Σ : Signature} :
  SubstBaseProperties (term := term) (ta := de).
Proof.
  constructor.
  - intros * wfΓ hin; exact (wfVar wfΓ hin).
  - intros * h; inversion h; split; assumption.
  - intros * h; exact (TypeRefl h).
  - intros * h; exact (TermRefl h).
Qed.
