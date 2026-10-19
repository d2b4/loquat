(** Transitivity of the logical relation of D2-W: reducible
    equality of types composes, and the composite witness relates the
    composite of related terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, from the
    end of section TransitivityLemmas to transLR.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Inversion, .Escape, .Irrelevance,
    .Symmetry, .TransitivityLemmas, .TransitivityLemmasSigId, Equations,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Inversion Escape Irrelevance Symmetry
  TransitivityLemmas TransitivityLemmasSigId.
From Equations Require Import Equations.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.

Section Transitivity.
  Context `{GenericTypingProperties}.

  Lemma transNatRedTmEq {Γ} :
    (forall t u, NatRedTmEq Γ t u -> forall v, NatRedTmEq Γ u v -> NatRedTmEq Γ t v) ×
    (forall t u, NatPropEq Γ t u -> forall v, NatPropEq Γ u v -> NatPropEq Γ t v).
  Proof.
    apply NatRedEqInduction.
    - intros * rL rR eq prop ih ? Ruv.
      set (Rtu := Build_NatRedTmEq _ _ rL rR eq prop).
      pose proof (equ := whredtm_det (whredtmR Rtu) (whredtmL Ruv)); cbn in equ; subst.
      depelim Ruv; cbn in *; econstructor; tea.
      + etransitivity; tea.
      + now eapply ih.
    - intros ? h; inversion h as [| | ?? [?? whz%convneu_whne]]; subst.
      1: constructor.
      inversion whz.
    - intros ??? ih ? h; inversion h as [| | ?? [?? whs%convneu_whne]]; subst.
      2: inversion whs.
      constructor; eauto.
    - intros ?? [?? conv] ? h; inversion h as [ | |??  []]; subst.
      1,2: symmetry in conv; eapply convneu_whne in conv; inversion conv.
      do 2 constructor; tea; now etransitivity.
  Qed.

  Definition transLRU@{h i j k l h' i' j' k' l' v} {l1}
    (ih : forall l', l' << l1 ->
      forall Γ l2 A B C (RAB : [Γ ||-<l'> A ≅ B]) (RBC : [Γ ||-<l2> B ≅ C]),
        trans@{h i j k h' i' j' k' v} RAB RBC)
    {Γ l2 A B C}
    (h : [Γ ||-U<l1> A ≅ B]) (h' : [Γ ||-U<l2> B ≅ C]) :
    trans@{i j k l i' j' k' l' v} (LRU_ h) (LRU_ h').
  Proof.
    unshelve econstructor.
    + apply LRU_; destruct h, h'; now econstructor.
    + assert (eq : h.(URedTy.level) = h'.(URedTy.level)) by now destruct h.(URedTy.lt), h'.(URedTy.lt).
      cbn; intros ??? [? ru] [ru' rv]; unshelve econstructor; tea; cbn.
      * destruct rv; now econstructor.
      * cbn; etransitivity; tea.
        replace (URedTm.te ru) with (URedTm.te ru'); tea.
        refine (whredtm_det (whredtm ru') (whredtm ru)).
      * eapply redTyRecBwd; eapply ih.
        1: apply URedTy.lt.
        all: now eapply redTyRecFwd.
  Qed.

  Lemma transLR_rec@{h i j k l h' i' j' k' l' v} {l}
    (ih : forall l', l' << l ->
      forall Γ l2 A B C (RAB : [Γ ||-<l'> A ≅ B]) (RBC : [Γ ||-<l2> B ≅ C]),
        trans@{h i j k h' i' j' k' v} RAB RBC)
    Γ l2 A B C (RAB : [Γ ||-<l> A ≅ B]) (RBC : [Γ ||-<l2> B ≅ C]) :
    trans@{i j k l i' j' k' l' v} RAB RBC.
  Proof.
    pose (i := invLREqL_whred' RAB RBC).
    revert ih l2 C RBC i; indLR RAB.
    - intros h ih ? ? ? [h']; subst; now eapply transLRU.
    - intros neAB _ ??? [neBC []]; subst; now eapply transLRne.
    - intros ΠAB ? ihdom ihcod ??? [ΠBC []]; cbn in *; subst; eapply transLRΠ; eauto.
    - intros NAB _ ??? [NBC]; subst; unshelve econstructor.
      + apply LRNat_; destruct NAB, NBC; now econstructor.
      + intros ???; cbn; intros ?; now eapply transNatRedTmEq.
    - intros EAB _ ??? [EBC]; subst; unshelve econstructor.
      + apply LREmpty_; destruct EAB, EBC; now econstructor.
      + intros ???; cbn; intros Rtu Ruv.
        pose proof (equ := whredtm_det (whredtmR Rtu) (whredtmL Ruv)); cbn in equ.
        destruct Rtu as [???? []], Ruv as [???? []]; cbn in equ; econstructor; tea.
        constructor; tea; subst; now etransitivity.
    - intros ΣAB ? ihdom ihcod ??? [ΣBC []]; cbn in *; subst; eapply transLRΣ; eauto.
    - intros IAB ihty ???? [IBC []]; cbn in *; subst.
      eapply transLRId; eauto.
  Qed.

  Theorem transLR0@{i j k l i' j' k' l' v}  {Γ l2 A B C} (RAB : [Γ ||-<zero> A ≅ B]) (RBC : [Γ ||-<l2> B ≅ C]) :
    trans@{i j k l i' j' k' l' v} RAB RBC.
  Proof.
    eapply transLR_rec; intros ? h; inversion h.
  Qed.

  Theorem transLR@{h i j k l h' i' j' k' l' v} {Γ l1 l2 A B C}
    (RAB : [Γ ||-<l1> A ≅ B]) (RBC : [Γ ||-<l2> B ≅ C]) :
    trans@{i j k l i' j' k' l' v} RAB RBC.
  Proof.
    destruct l1; [eapply transLR0| apply transLR_rec].
    intros ? h; inversion h; intros; eapply transLR0.
  Qed.

End Transitivity.
