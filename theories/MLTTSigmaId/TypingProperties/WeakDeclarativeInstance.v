(** Declarative typing of D2, with the weak notion of neutral
    conversion, is an instance of the generic typing interface.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d.

    After the module, the instances of the classes of LibLogRel's
    SubstProperties at the declarative rules and the substitution
    theorem, and of LibLogRel's SubstElimSucc, the natural numbers'
    type and the successor of the last variable. The sections of
    LogRel-Coq's file theories/TypingProperties/SubstConsequences.v at
    the same commit are LibLogRel's, generic over the terms, whose
    lemmas the callers use directly: MoreSubst, the substitution of one
    and of two terms, is SubstSingle, and ElimSuccHyp, the
    well-formedness of the type of the successor case of the recursor
    and its conversion, is SubstElimSucc. This part was
    TypingProperties/SubstConsequences.v here until 2026-11-16.

    System: MLTTSigmaId. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTSigmaId.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition.
From Loquat.LibLogRel Require Import SubstProperties SubstElimSucc.
From Loquat.LibLogRel Require SubstBasics.

Module WeakDeclarativeTypingProperties.
  Export DeclarativeTypingData.

  Import WeakDeclarativeTypingData.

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

  #[export, refine] Instance WfTypeUnivDeclProperties : WfTypeUnivProperties de := {}.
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

  #[export, refine] Instance TypingDeclProperties : TypingProperties de := {}.
  Proof.
    all: intros; now econstructor.
  Qed.

  #[export, refine] Instance TypingUnivDeclProperties : TypingUnivProperties de := {}.
  Proof.
    all: intros; now econstructor.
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

  #[export, refine] Instance ConvTypeUnivDeclProperties : ConvTypeUnivProperties de := {}.
  Proof.
  - now econstructor.
  - econstructor.
    now econstructor.
  Qed.

  #[export, refine] Instance ConvTypeDeclProperties : ConvTypeProperties de := {}.
  Proof.
  - now econstructor.
  - now econstructor.
  - now econstructor.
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

  #[export, refine] Instance ConvTermUnivDeclProperties : ConvTermUnivProperties de := {}.
  Proof.
  - intros.
    now econstructor.
  - intros.
    now econstructor.
  - now do 2 econstructor.
  - now do 2 econstructor.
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

  #[export, refine] Instance ConvNeuIdElimDeclProperties : ConvNeuIdElimProperties (ta := de) := {}.
  Proof.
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
    + now constructor.
  - intros; split.
    + repeat (econstructor; tea).
      now eapply boundary_tm_ctx.
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros; split.
    + repeat (econstructor; tea).
    + eapply redalg_one_step; constructor.
    + now constructor.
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
    + now constructor.
  - intros * [? r ?]; split; refold.
    + now econstructor.
    + now apply redalg_fst.
    + now econstructor.
  - intros; split; refold.
    + econstructor; now constructor.
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros * [? r ?]; split; refold.
    + now econstructor.
    + now apply redalg_snd.
    + now econstructor.
  Qed.

  #[export, refine] Instance RedTermIdElimDeclProperties : RedTermIdElimProperties (ta := de) := {}.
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
    + now constructor.
  Qed.

  #[export, refine] Instance RedTypeTermDeclProperties : RedTypeTermProperties de := {}.
  Proof.
  intros.
  now eapply redtydecl_term.
  Qed.

  #[export] Instance DeclarativeTypingProperties : GenericTypingProperties de _ _ _ _ _ _ _ _ := {}.

End WeakDeclarativeTypingProperties.

Import WeakDeclarativeTypingProperties.

(** The library's hypotheses (LibLogRel's SubstProperties) at the
    declarative rules and the substitution theorem. *)
#[export] Instance SubstBaseProperties_de :
  SubstBaseProperties (term := term) (ta := de).
Proof.
  constructor.
  - intros * wfΓ hin; exact (wfVar wfΓ hin).
  - intros * h; inversion h; split; assumption.
  - intros * h; exact (TypeRefl h).
  - intros * h; exact (TermRefl h).
Qed.

#[export] Instance SubstTheoremProperties_de `{!TypingSubst de} :
  SubstTheoremProperties (term := term) (ta := de).
Proof.
  constructor; intros * wfΔ hσ h.
  - exact (ty_subst wfΔ hσ h).
  - exact (tm_subst wfΔ hσ h).
  - exact (ty_conv_subst wfΔ (SubstBasics.subst_refl hσ) h).
  - exact (tm_conv_subst wfΔ (SubstBasics.subst_refl hσ) h).
Qed.

#[export] Instance SubstConvProperties_de `{!TypingSubst de} :
  SubstConvProperties (term := term) (ta := de).
Proof.
  constructor; intros * wfΔ hσ h.
  - exact (ty_conv_subst wfΔ hσ h).
  - exact (tm_conv_subst wfΔ hσ h).
Qed.

(** The natural numbers' type and the successor of the last variable,
    hypotheses of the library's lemmas on the successor case of the
    recursor (LibLogRel's SubstElimSucc). *)
#[export] Instance ElimSuccTypingProperties_de :
  ElimSuccTypingProperties (term := term) (ta := de).
Proof.
  constructor.
  - intros * wfΓ; now do 2 econstructor.
  - intros * wfΓ; do 2 econstructor; [exact wfΓ|exact (in_here _ _)].
Qed.
