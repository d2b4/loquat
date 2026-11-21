(** The families' rules at D5-Ind's declarative judgments: the
    instances of Families/Rules.v's FamilyRules and
    Families/Congruence.v's FamilyCongruence at the judgments of
    DeclarativeTyping.v, through DeclarativeInstances.v's binding of
    the typing notations, with the telescope judgments read as
    Families/Rules.v's tele_ty and Families/Congruence.v's tele_conv
    and back.

    Source: Written here, for the assembly of D5-Ind
    (docs/plans/d5-families.md, part (i7c)), following the classes of
    Families/Rules.v and Families/Congruence.v, whose rules
    DeclarativeTyping.v's families' rules state.

    System: MLTTTarget_Ind. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget_Ind.AutoSubst Require Import FamilyInstances.
From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.Families Require Import Schema Rules Congruence.

Set Primitive Projections.


Section FamilyInstances.
  Context {Σ : Signature}.
  Import DeclarativeTypingData.

  (** The telescope judgments are Families/Rules.v's [tele_ty] and
      Families/Congruence.v's [tele_conv] at the judgments. *)
  Lemma tele_typing_ty Γ pre ts D :
    TeleTypingDecl Γ pre ts D -> tele_ty (ta := de) Γ pre ts D.
  Proof. induction 1; cbn; [exact tt | split; assumption]. Qed.

  Lemma tele_ty_typing Γ pre ts D :
    tele_ty (ta := de) Γ pre ts D -> TeleTypingDecl Γ pre ts D.
  Proof.
    revert pre D; induction ts as [|t ts IH]; intros pre [|A D] H; cbn in H;
      try contradiction; [constructor|].
    destruct H as [Ht H]; constructor; [exact Ht | now apply IH].
  Qed.

  Lemma tele_conv_conv Γ pre ts us D :
    TeleConvDecl Γ pre ts us D -> tele_conv (ta := de) Γ pre ts us D.
  Proof. induction 1; cbn; [exact tt | split; assumption]. Qed.

  Lemma tele_conv_decl Γ pre ts us D :
    tele_conv (ta := de) Γ pre ts us D -> TeleConvDecl Γ pre ts us D.
  Proof.
    revert pre us D; induction ts as [|t ts IH]; intros pre [|u us] [|A D] H;
      cbn in H; try contradiction; [constructor|].
    destruct H as [Ht H]; constructor; [exact Ht | now apply IH].
  Qed.

  #[export] Instance FamilyRules_Decl : FamilyRules (ta := de) Σ.
  Proof.
    split; intros.
    - eapply wfTypeInd; eauto using tele_ty_typing.
    - eapply wfTermCon; eauto using tele_ty_typing.
    - eapply wfTermElim; eauto using tele_ty_typing.
    - eapply TermElimIota; eauto using tele_ty_typing.
  Qed.

  #[export] Instance FamilyCongruence_Decl : FamilyCongruence (ta := de) Σ.
  Proof.
    split; intros.
    - eapply TypeIndCong; eauto using tele_conv_decl.
    - eapply TermConCong; eauto using tele_conv_decl.
    - eapply TermElimCong; eauto using tele_conv_decl.
  Qed.

End FamilyInstances.
