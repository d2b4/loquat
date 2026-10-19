(** Weak-head normal forms, neutral terms and canonical forms of D5 are
    stable under renaming, in both directions.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/NormalForms.v at commit 9ca549d. This file is its
    last part. The lemmas for lifts and codes, isLift_ren and
    isCode_ren, and those for booleans and sums, isBool_ren and
    isSum_ren, are written here.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics,
    MLTTTarget.AutoSubst.Extra, MLTTTarget.Syntax.Context,
    MLTTTarget.Syntax.NormalForms, MLTTTarget.Syntax.NormalFormsCanonical,
    Equations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Equations Require Import Equations.
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget.AutoSubst Require Import Extra.
From Loquat.MLTTTarget.Syntax Require Import Context NormalForms
  NormalFormsCanonical.

(** ** Normal and neutral forms are stable by renaming *)

Section RenWhnf.

  #[local] Ltac push_renaming :=
  repeat match goal with
  | eq : _ = ?t⟨_⟩ |- _ =>
      destruct t ; cbn in * ; try solve [congruence] ;
      inversion eq ; subst ; clear eq
  end.

  Variable (ρ : nat -> nat).

  Lemma isLift_ren t : isLift (t⟨ρ⟩) = isLift t.
  Proof.
    now destruct t.
  Qed.

  Lemma whne_ren t : whne (t⟨ρ⟩) <~> whne t.
  Proof.
    split.
    - remember t⟨ρ⟩ as t'.
      intros Hne.
      induction Hne in t, Heqt' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      now rewrite <- isLift_ren.
    - induction 1 ; cbn.
      all: econstructor ; tea.
      now rewrite isLift_ren.
  Qed.

  Lemma whnf_ren t : whnf (t⟨ρ⟩) <~> whnf t.
  Proof.
    split.
    - remember t⟨ρ⟩ as t'.
      intros Hnf.
      induction Hnf in t, Heqt' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isType_ren A : isType (A⟨ρ⟩) <~> isType A.
  Proof.
    split.
    - remember A⟨ρ⟩ as A'.
      intros Hty.
      induction Hty in A, HeqA' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isPosType_ren A : isPosType (A⟨ρ⟩) <~> isPosType A.
  Proof.
    split.
    - remember A⟨ρ⟩ as A'.
      intros Hty.
      induction Hty in A, HeqA' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isCode_ren a : isCode (a⟨ρ⟩) <~> isCode a.
  Proof.
    split.
    - remember a⟨ρ⟩ as a'.
      intros Hc.
      induction Hc in a, Heqa' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isFun_ren f : isFun (f⟨ρ⟩) <~> isFun f.
  Proof.
    split.
    - remember f⟨ρ⟩ as f'.
      intros Hfun.
      induction Hfun in f, Heqf' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isPair_ren p : isPair (p⟨ρ⟩) <~> isPair p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hpair.
      induction Hpair in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isId_ren p : isId (p⟨ρ⟩) <~> isId p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hid.
      induction Hid in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isBool_ren p : isBool (p⟨ρ⟩) <~> isBool p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hb.
      induction Hb in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isSum_ren p : isSum (p⟨ρ⟩) <~> isSum p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hs.
      induction Hs in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isCanonical_ren t : isCanonical (t⟨ρ⟩) <~> isCanonical t.
  Proof.
    split.
    all: destruct t ; cbn ; inversion 1.
    all: now econstructor.
  Qed.

End RenWhnf.

#[global] Hint Resolve whne_ren whnf_ren isType_ren isPosType_ren isCode_ren isFun_ren isId_ren isBool_ren isSum_ren
  isCanonical_ren : gen_typing.
