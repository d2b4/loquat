(** Canonical forms of D5-Ind, which with neutral terms make up the
    weak-head normal forms: D5's, with a family's former and its
    constructors; and the weak-head normal forms, neutral terms and
    canonical forms stable under renaming, in both directions, a
    family's former and constructors renaming to the same forms and its
    eliminator at a renamed scrutinee neutral as the scrutinee is.

    Source: Adapted from D5's files MLTTTarget/Syntax/NormalFormsCanonical.v
    and MLTTTarget/Syntax/NormalFormsRen.v, themselves adapted from
    LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
    Martin-Löf à la Coq, CPP 2024) at commit 9ca549d, as D5's files'
    headers and ledger rows record; in one file, as the second alone
    would be identical to D5's, its proofs taking the family's cases
    unchanged. The family's canonical forms are written here.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import Extra.
From Loquat.MLTTTarget_Ind.Syntax Require Import NormalForms.

(** ** Canonical forms *)

Inductive isCanonical : term -> Type :=
  | can_tSort {s} : isCanonical (tSort s)
  | can_tProd {A B} : isCanonical (tProd A B)
  | can_tLambda {A t} : isCanonical (tLambda A t)
  | can_tNat : isCanonical tNat
  | can_tZero : isCanonical tZero
  | can_tSucc {n} : isCanonical (tSucc n)
  | can_tEmpty : isCanonical tEmpty
  | can_tSig {A B} : isCanonical (tSig A B)
  | can_tPair {A B a b}: isCanonical (tPair A B a b)
  | can_tId {A x y}: isCanonical (tId A x y)
  | can_tRefl {A x}: isCanonical (tRefl A x)
  | can_tUnit : isCanonical tUnit
  | can_tTt : isCanonical tTt
  | can_tBool : isCanonical tBool
  | can_tTrue : isCanonical tTrue
  | can_tFalse : isCanonical tFalse
  | can_tSum {A B} : isCanonical (tSum A B)
  | can_tInl {A B a} : isCanonical (tInl A B a)
  | can_tInr {A B b} : isCanonical (tInr A B b)
  | can_cU {l j} : isCanonical (cU l j)
  | can_cNat {l} : isCanonical (cNat l)
  | can_cEmpty {l} : isCanonical (cEmpty l)
  | can_cProd {a b} : isCanonical (cProd a b)
  | can_cSig {a b} : isCanonical (cSig a b)
  | can_cId {a x y} : isCanonical (cId a x y)
  | can_cUnit {l} : isCanonical (cUnit l)
  | can_cBool {l} : isCanonical (cBool l)
  | can_cSum {a b} : isCanonical (cSum a b)
  | can_tInd {d ps is} : isCanonical (tInd d ps is)
  | can_tCon {d k ps xs} : isCanonical (tCon d k ps xs).

#[global] Hint Constructors isCanonical : gen_typing.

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
