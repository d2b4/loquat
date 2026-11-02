(** A generic typing instance for D2-W whose judgments only ask
    for weak-head normalisation: conversion holds of normalising terms,
    neutral conversion of neutrals, and reduction is untyped reduction.
    The logical relation over it gives normalisation.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Normalisation up to the instance
    DeclarativeTypingProperties for the tag nf. The tag and its instances are global
    here, in a module, so that another file can use them. As adapted in
    MLTTSigmaId/TypingProperties/NormalisationInstance.v, with J's
    reduction removed and the neutral conversion of J and tIdElimComp,
    and the instance TypingIdElimCompNfProperties, written here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll,
    MLTTSigmaId_WeakJ.TypingProperties.NormalisationDefinition, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import NormalisationDefinition.

(** ** Weak-head normalisation *)

Section Normalising.

  Lemma norm_wk : forall t (ρ : nat -> nat), normalising t -> normalising t⟨ρ⟩.
  Proof.
    intros * [r].
    exists r⟨ρ⟩.
    + now apply credalg_wk.
    + now apply whnf_ren.
  Qed.

  Lemma norm_exp : forall t u, [t ⤳* u] -> normalising u -> normalising t.
  Proof.
    intros t u ? [r].
    exists r; tea.
    now etransitivity.
  Qed.

  Lemma norm_whnf : forall t, whnf t -> normalising t.
  Proof.
    intros; exists t; tea.
    reflexivity.
  Qed.

  Lemma norm_isFun : forall t, isFun t -> normalising t.
  Proof.
    intros t []; apply norm_whnf; now constructor.
  Qed.

  Lemma norm_isPair : forall t, isPair t -> normalising t.
  Proof.
    intros t []; apply norm_whnf; now constructor.
  Qed.

End Normalising.

Definition nf : tag := mkTag.

Module NfTyping.

  #[export] Instance WfContextNf : WfContext nf := fun Γ => True.
  #[export] Instance WfTypeNf : WfType nf := fun Γ A => True.
  #[export] Instance TypingNf : Typing nf := fun Γ A t => True.
  #[export] Instance ConvTypeNf : ConvType nf := fun Γ A B => normalising A × normalising B.
  #[export] Instance ConvTermNf : ConvTerm nf := fun Γ A t u => normalising t × normalising u.
  #[export] Instance ConvNeuConvNf : ConvNeuConv nf := fun Γ A m n => whne m × whne n.
  #[export] Instance RedTypeNf : RedType nf := fun Γ A B => [A ⤳* B].
  #[export] Instance RedTermNf : RedTerm nf := fun Γ A t u => [t ⤳* u].

  #[export, refine] Instance WfCtxNfProperties : WfContextProperties (ta := nf) := {}.
  Proof.
  all: try constructor.
  Qed.

  #[export, refine] Instance WfTypeBaseNfProperties : WfTypeBaseProperties nf := {}.
  Proof.
  all: try constructor.
  Qed.

  #[export, refine] Instance WfTypeUnivNfProperties : WfTypeUnivProperties nf := {}.
  Proof.
  all: try constructor.
  Qed.

  #[export, refine] Instance WfTypeNfProperties : WfTypeProperties nf := {}.
  Proof.
  all: try constructor.
  Qed.

  #[export, refine] Instance TypingBaseNfProperties : TypingBaseProperties nf := {}.
  Proof.
  all: try constructor.
  Qed.

  #[export, refine] Instance TypingNfProperties : TypingProperties nf := {}.
  Proof.
  all: try constructor.
  Qed.

  #[export, refine] Instance TypingUnivNfProperties : TypingUnivProperties nf := {}.
  Proof.
  all: try constructor.
  Qed.

  #[export, refine] Instance TypingIdElimCompNfProperties :
    TypingIdElimCompProperties (ta := nf) := {}.
  Proof.
  all: try constructor.
  Qed.

  #[export, refine] Instance ConvTypeBaseNfProperties : ConvTypeBaseProperties nf := {}.
  Proof.
  + intros; split.
    - intros t u []; now split.
    - intros t u v [] []; now split.
  + intros * ? []; split; now apply norm_wk.
  + intros * ? ? []; split; now eapply norm_exp.
  Qed.

  #[export, refine] Instance ConvTypeUnivNfProperties : ConvTypeUnivProperties nf := {}.
  Proof.
  all: try (intros; split; apply norm_whnf; now constructor).
  + intros * []; now split.
  Qed.

  #[export, refine] Instance ConvTypeNfProperties : ConvTypeProperties nf := {}.
  Proof.
  all: try (intros; split; apply norm_whnf; now constructor).
  Qed.

  #[export, refine] Instance ConvTermBaseNfProperties : ConvTermBaseProperties nf := {}.
  Proof.
  + intros; split.
    - intros t u []; now split.
    - intros t u v [] []; now split.
  + intros * [] ?; now split.
  + intros * ? []; split; now apply norm_wk.
  + intros * ? ? ? ? ? ? []; split; now eapply norm_exp.
  Qed.

  #[export, refine] Instance ConvTermNfProperties : ConvTermProperties nf := {}.
  Proof.
  all: try (intros; split; apply norm_whnf; now constructor).
  + intros * ? []; split; now apply norm_whnf, whnf_whne.
  + intros * ? ? ? Hf ? Hg []; split.
    - apply norm_isFun; destruct Hf as [|? []]; now constructor.
    - apply norm_isFun; destruct Hg as [|? []]; now constructor.
  + intros * ? ? ? Hp ? Hp' ?; split; apply norm_isPair.
    - destruct Hp as [|? []]; now constructor.
    - destruct Hp' as [|? []]; now constructor.
  Qed.

  #[export, refine] Instance ConvTermUnivNfProperties : ConvTermUnivProperties nf := {}.
  Proof.
  all: try (intros; split; apply norm_whnf; now constructor).
  Qed.

  #[export, refine] Instance ConvNeuBaseNfProperties : ConvNeuBaseProperties nf := {}.
  Proof.
  + intros; split.
    - intros t u []; now split.
    - intros t u v [] []; now split.
  + intros * [] ?; now split.
  + intros * ? []; split; now apply whne_ren.
  + intros * []; assumption.
  Qed.

  #[export, refine] Instance ConvNeuNfProperties : ConvNeuProperties nf := {}.
  Proof.
  + intros; split; constructor.
  + intros * [] ?; split; now constructor.
  + intros * ? ? ? []; split; now constructor.
  + intros * ? []; split; now constructor.
  + intros * []; split; now constructor.
  + intros * []; split; now constructor.
  Qed.

  #[export, refine] Instance ConvNeuIdElimNfProperties : ConvNeuIdElimProperties (ta := nf) := {}.
  Proof.
  + intros; split; now constructor.
  + intros; split; now constructor.
  Qed.

  #[export, refine] Instance RedTermBaseNfProperties : RedTermBaseProperties nf := {}.
  Proof.
  all: try now (intros; apply redalg_one_step; constructor).
  + intros; now apply credalg_wk.
  + intros; eassumption.
  + now constructor.
  + intros; assumption.
  + intros; reflexivity.
  Qed.

  #[export, refine] Instance RedTermNfProperties : RedTermProperties nf := {}.
  Proof.
  all: try now (intros; apply redalg_one_step; constructor).
  + intros; now apply redalg_app.
  + intros; now apply redalg_natElim.
  + intros; now apply redalg_natEmpty.
  + intros; now apply redalg_fst.
  + intros; now apply redalg_snd.
  Qed.

  #[export, refine] Instance RedTypeNfProperties : RedTypeProperties nf := {}.
  Proof.
  all: try now intros; eassumption.
  + intros; now apply credalg_wk.
  + constructor.
  + intros; reflexivity.
  Qed.

  #[export, refine] Instance RedTypeTermNfProperties : RedTypeTermProperties nf := {}.
  Proof.
  intros; eassumption.
  Qed.

  #[export] Instance NfTypingProperties : GenericTypingProperties nf _ _ _ _ _ _ _ _ := {}.

End NfTyping.
