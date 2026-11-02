(** Transitivity of the logical relation of the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms: if
    A and B are reducibly equal, and B and C, then so are A and C, and the
    witnesses compose the terms they relate.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, from the
    end of section TransitivityLemmas to transLR. Moved here from the
    copies of Transitivity.v in MLTTSigmaId and MLTTSigmaId_WeakJ, with
    the terms made a parameter, the term formers found by instance
    resolution (LibLogRel.TermFormers), and the inversions on zero and
    successor by the laws of LibLogRel.TermFormerLaws.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.TermFormerLaws, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties, the property
    classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.ConvNeuBaseProperties, LibLogRel.RedTypeProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.SigIdTypingProperties,
    LibLogRel.SigIdConvTermProperties and LibLogRel.SigIdRedTermProperties,
    LibLogRel.SigIdGenericConsequences, LibLogRel.GenericDeterminism,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude, .LogRelUniverse,
    .LogRelNe, .LogRelPoly, .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig,
    .LogRelId, .LogRelDef, .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.LogRelEscape, LibLogRel.LogRelInversion, LibLogRel.LogRelFold,
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.LogRelIrrelevance,
    LibLogRel.LogRelSymmetry, LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.SubstitutionLaws, LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.WellWeakening, LibLogRel.Syntax.WeakeningSubstLemmas,
    LibLogRel.AutoSubst, Equations, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
(** Loaded for the rewriting schemes of eq that they declare, which
    subst would otherwise declare inside the polymorphic sections below,
    where it cannot. *)
From Stdlib Require EqdepFacts.
From Equations.Prop Require EqDecInstances.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdRedTermProperties SigIdGenericConsequences
  GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WeakeningSubstLemmas.

Import UnscopedNotations.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.

Section Transitivity.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}.

  (** Instance resolution does not find symmetry and transitivity of
      conversion at a type that is a term former, such as U or Nat, whose type is a
      class of LibLogRel.TermFormers, so it is given directly. *)
  #[local] Hint Extern 1 (Symmetric (conv_neu_ty _ _)) =>
    exact (PER_Symmetric (PER := convneu_equiv)) : typeclass_instances.
  #[local] Hint Extern 1 (Symmetric (conv_term _ _)) =>
    exact (PER_Symmetric (PER := convtm_equiv)) : typeclass_instances.
  #[local] Hint Extern 1 (Transitive (conv_neu_ty _ _)) =>
    exact (PER_Transitive (PER := convneu_equiv)) : typeclass_instances.
  #[local] Hint Extern 1 (Transitive (conv_term _ _)) =>
    exact (PER_Transitive (PER := convtm_equiv)) : typeclass_instances.

  Let NatRedTmEq Γ := NatRedTmEq.NatRedTmEq (term := term) (Nat := Nat)
    (Zero := Zero) (Succ := Succ) Γ.
  Let NatPropEq Γ := NatRedTmEq.NatPropEq (term := term) (Nat := Nat)
    (Zero := Zero) (Succ := Succ) Γ.

  Lemma transNatRedTmEq {Γ} :
    (forall t u, NatRedTmEq Γ t u -> forall v, NatRedTmEq Γ u v -> NatRedTmEq Γ t v) ×
    (forall t u, NatPropEq Γ t u -> forall v, NatPropEq Γ u v -> NatPropEq Γ t v).
  Proof.
    unshelve epose proof (h := NatRedTmEq._NatRedEqInduction (term := term)
      (Nat := Nat) (Zero := Zero) (Succ := Succ) (Γ := Γ)
      (fun t u _ => forall v, NatRedTmEq Γ u v -> NatRedTmEq Γ t v)
      (fun t u _ => forall v, NatPropEq Γ u v -> NatPropEq Γ t v) _ _ _ _); cbn.
    - intros * rL rR eq prop ih ? Ruv.
      set (Rtu := NatRedTmEq.Build_NatRedTmEq _ _ rL rR eq prop).
      pose proof (equ := whredtm_det (whredtmR Rtu) (whredtmL Ruv)); cbn in equ; subst.
      depelim Ruv; cbn in *; econstructor; tea.
      + etransitivity; tea.
      + now eapply ih.
    - intros ? h.
      remember Zero as z eqn:Ez in h.
      destruct h as [| ?? Rn | ?? [?? whz%convneu_whne]].
      + constructor.
      + destruct (Zero_Succ (term := term) (eq_sym Ez)).
      + subst; destruct (whne_Zero whz).
    - intros ??? ih ? h.
      match type of h with NatPropEq _ ?s _ =>
        remember s as s' eqn:Es in h end.
      destruct h as [| ?? Rn | ?? [?? whs%convneu_whne]].
      + destruct (Zero_Succ (term := term) Es).
      + apply (Succ_inj (term := term)) in Es; subst; constructor; now eapply ih.
      + subst; destruct (whne_Succ whs).
    - intros ?? [?? conv] ? h; inversion h as [ | |??  []]; subst.
      1: symmetry in conv; eapply convneu_whne in conv; destruct (whne_Zero conv).
      1: symmetry in conv; eapply convneu_whne in conv; destruct (whne_Succ conv).
      do 2 constructor; tea; now etransitivity.
    - destruct h as [h1 h2]; split; [exact h1|exact h2].
  Qed.

  Definition transLRU@{h i j k l h' i' j' k' l' v} {l1}
    (ih : forall l', l' << l1 ->
      forall Γ l2 A B C (RAB : [Γ ||-<l'> A ≅ B]) (RBC : [Γ ||-<l2> B ≅ C]),
        trans@{h i j k h' i' j' k' v} RAB RBC)
    {Γ l2 A B C}
    (h : URedTy (term := term) (U := U) l1 Γ A B)
    (h' : URedTy (term := term) (U := U) l2 Γ B C) :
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
    - intros h ih ? ? ? i; invLRHead i; destruct i as [h']; subst; now eapply transLRU.
    - intros neAB _ ??? i; invLRHead i; destruct i as [neBC []]; subst; now eapply transLRne.
    - intros ΠAB ? ihdom ihcod ??? i; invLRHead i; destruct i as [ΠBC []]; cbn in *; subst; eapply transLRΠ; eauto.
    - intros NAB _ ??? i; invLRHead i; destruct i as [NBC]; subst; unshelve econstructor.
      + apply LRNat_; destruct NAB, NBC; now econstructor.
      + intros ???; cbn; intros ?; now eapply transNatRedTmEq.
    - intros EAB _ ??? i; invLRHead i; destruct i as [EBC]; subst; unshelve econstructor.
      + apply LREmpty_; destruct EAB, EBC; now econstructor.
      + intros ???; cbn; intros Rtu Ruv.
        pose proof (equ := whredtm_det (whredtmR Rtu) (whredtmL Ruv)); cbn in equ.
        destruct Rtu as [???? []], Ruv as [???? []]; cbn in equ; econstructor; tea.
        constructor; tea; subst; now etransitivity.
    - intros ΣAB ? ihdom ihcod ??? i; invLRHead i; destruct i as [ΣBC []]; cbn in *; subst; eapply transLRΣ; eauto.
    - intros IAB ihty ???? i; invLRHead i; destruct i as [IBC []]; cbn in *; subst.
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
