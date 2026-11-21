(** The terms of D5-Ind: D5's terms, MLTT with Σ, identity types, a
    hierarchy of Tarski universes, unit, booleans and binary sums, and
    the three forms of inductive families, a family's former
    tInd d ps is, its constructors tCon d k ps xs and its eliminator
    tElim d ps P bs is t, which hold lists of terms and bind no
    variable; the congruence lemmas of the constructors, three laws of
    List.map that the family forms' cases of the σ-calculus laws use,
    and renaming on de Bruijn indices.

    Source: Adapted from D5's file MLTTTarget/AutoSubst/Ast.v, itself
    adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024) at commit 9ca549d, as D5's
    file's header and ledger row record. The family forms' cases are
    written here, each list of terms through List.map and the laws' list
    lemmas, in the form of the other cases.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From Stdlib Require List.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.

Inductive term : Type :=
  | tRel : nat -> term
  | tSort : nat -> term
  | tProd : term -> term -> term
  | tLambda : term -> term -> term
  | tApp : term -> term -> term
  | tNat : term
  | tZero : term
  | tSucc : term -> term
  | tNatElim : term -> term -> term -> term -> term
  | tEmpty : term
  | tEmptyElim : term -> term -> term
  | tSig : term -> term -> term
  | tPair : term -> term -> term -> term -> term
  | tFst : term -> term
  | tSnd : term -> term
  | tId : term -> term -> term -> term
  | tRefl : term -> term -> term
  | tIdElim : term -> term -> term -> term -> term -> term -> term
  | tUnit : term
  | tTt : term
  | tBool : term
  | tTrue : term
  | tFalse : term
  | tBoolElim : term -> term -> term -> term -> term
  | tSum : term -> term -> term
  | tInl : term -> term -> term -> term
  | tInr : term -> term -> term -> term
  | tSumElim : term -> term -> term -> term -> term -> term -> term
  | tEl : term -> term
  | cU : nat -> nat -> term
  | cNat : nat -> term
  | cEmpty : nat -> term
  | cProd : term -> term -> term
  | cSig : term -> term -> term
  | cId : term -> term -> term -> term
  | cUnit : nat -> term
  | cBool : nat -> term
  | cSum : term -> term -> term
  | cLift : term -> term
  | tInd : nat -> list term -> list term -> term
  | tCon : nat -> nat -> list term -> list term -> term
  | tElim : nat -> list term -> term -> list term -> list term -> term -> term.

Lemma congr_tSort {s0 : nat} {t0 : nat} (H0 : s0 = t0) :
  tSort s0 = tSort t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tSort x) H0)).
Qed.

Lemma congr_tProd {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tProd s0 s1 = tProd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tProd x s1) H0))
         (ap (fun x => tProd t0 x) H1)).
Qed.

Lemma congr_tLambda {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tLambda s0 s1 = tLambda t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tLambda x s1) H0))
         (ap (fun x => tLambda t0 x) H1)).
Qed.

Lemma congr_tApp {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tApp s0 s1 = tApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tApp x s1) H0))
         (ap (fun x => tApp t0 x) H1)).
Qed.

Lemma congr_tNat : tNat = tNat.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tZero : tZero = tZero.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tSucc {s0 : term} {t0 : term} (H0 : s0 = t0) :
  tSucc s0 = tSucc t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tSucc x) H0)).
Qed.

Lemma congr_tNatElim {s0 : term} {s1 : term} {s2 : term} {s3 : term}
  {t0 : term} {t1 : term} {t2 : term} {t3 : term} (H0 : s0 = t0)
  (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) :
  tNatElim s0 s1 s2 s3 = tNatElim t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans eq_refl (ap (fun x => tNatElim x s1 s2 s3) H0))
               (ap (fun x => tNatElim t0 x s2 s3) H1))
            (ap (fun x => tNatElim t0 t1 x s3) H2))
         (ap (fun x => tNatElim t0 t1 t2 x) H3)).
Qed.

Lemma congr_tEmpty : tEmpty = tEmpty.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tEmptyElim {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tEmptyElim s0 s1 = tEmptyElim t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tEmptyElim x s1) H0))
         (ap (fun x => tEmptyElim t0 x) H1)).
Qed.

Lemma congr_tSig {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tSig s0 s1 = tSig t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tSig x s1) H0))
         (ap (fun x => tSig t0 x) H1)).
Qed.

Lemma congr_tPair {s0 : term} {s1 : term} {s2 : term} {s3 : term} {t0 : term}
  {t1 : term} {t2 : term} {t3 : term} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) (H3 : s3 = t3) : tPair s0 s1 s2 s3 = tPair t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans (eq_trans eq_refl (ap (fun x => tPair x s1 s2 s3) H0))
               (ap (fun x => tPair t0 x s2 s3) H1))
            (ap (fun x => tPair t0 t1 x s3) H2))
         (ap (fun x => tPair t0 t1 t2 x) H3)).
Qed.

Lemma congr_tFst {s0 : term} {t0 : term} (H0 : s0 = t0) : tFst s0 = tFst t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tFst x) H0)).
Qed.

Lemma congr_tSnd {s0 : term} {t0 : term} (H0 : s0 = t0) : tSnd s0 = tSnd t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tSnd x) H0)).
Qed.

Lemma congr_tId {s0 : term} {s1 : term} {s2 : term} {t0 : term} {t1 : term}
  {t2 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  tId s0 s1 s2 = tId t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => tId x s1 s2) H0))
            (ap (fun x => tId t0 x s2) H1)) (ap (fun x => tId t0 t1 x) H2)).
Qed.

Lemma congr_tRefl {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tRefl s0 s1 = tRefl t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tRefl x s1) H0))
         (ap (fun x => tRefl t0 x) H1)).
Qed.

Lemma congr_tIdElim {s0 : term} {s1 : term} {s2 : term} {s3 : term}
  {s4 : term} {s5 : term} {t0 : term} {t1 : term} {t2 : term} {t3 : term}
  {t4 : term} {t5 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2)
  (H3 : s3 = t3) (H4 : s4 = t4) (H5 : s5 = t5) :
  tIdElim s0 s1 s2 s3 s4 s5 = tIdElim t0 t1 t2 t3 t4 t5.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans
                  (eq_trans
                     (eq_trans eq_refl
                        (ap (fun x => tIdElim x s1 s2 s3 s4 s5) H0))
                     (ap (fun x => tIdElim t0 x s2 s3 s4 s5) H1))
                  (ap (fun x => tIdElim t0 t1 x s3 s4 s5) H2))
               (ap (fun x => tIdElim t0 t1 t2 x s4 s5) H3))
            (ap (fun x => tIdElim t0 t1 t2 t3 x s5) H4))
         (ap (fun x => tIdElim t0 t1 t2 t3 t4 x) H5)).
Qed.

Lemma congr_tUnit : tUnit = tUnit.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tTt : tTt = tTt.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tBool : tBool = tBool.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tTrue : tTrue = tTrue.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tFalse : tFalse = tFalse.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tBoolElim {s0 : term} {s1 : term} {s2 : term} {s3 : term}
  {t0 : term} {t1 : term} {t2 : term} {t3 : term} (H0 : s0 = t0)
  (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) :
  tBoolElim s0 s1 s2 s3 = tBoolElim t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans eq_refl (ap (fun x => tBoolElim x s1 s2 s3) H0))
               (ap (fun x => tBoolElim t0 x s2 s3) H1))
            (ap (fun x => tBoolElim t0 t1 x s3) H2))
         (ap (fun x => tBoolElim t0 t1 t2 x) H3)).
Qed.

Lemma congr_tSum {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tSum s0 s1 = tSum t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tSum x s1) H0))
         (ap (fun x => tSum t0 x) H1)).
Qed.

Lemma congr_tInl {s0 : term} {s1 : term} {s2 : term} {t0 : term} {t1 : term}
  {t2 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  tInl s0 s1 s2 = tInl t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => tInl x s1 s2) H0))
            (ap (fun x => tInl t0 x s2) H1)) (ap (fun x => tInl t0 t1 x) H2)).
Qed.

Lemma congr_tInr {s0 : term} {s1 : term} {s2 : term} {t0 : term} {t1 : term}
  {t2 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  tInr s0 s1 s2 = tInr t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => tInr x s1 s2) H0))
            (ap (fun x => tInr t0 x s2) H1)) (ap (fun x => tInr t0 t1 x) H2)).
Qed.

Lemma congr_tSumElim {s0 : term} {s1 : term} {s2 : term} {s3 : term}
  {s4 : term} {s5 : term} {t0 : term} {t1 : term} {t2 : term} {t3 : term}
  {t4 : term} {t5 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2)
  (H3 : s3 = t3) (H4 : s4 = t4) (H5 : s5 = t5) :
  tSumElim s0 s1 s2 s3 s4 s5 = tSumElim t0 t1 t2 t3 t4 t5.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans
                  (eq_trans
                     (eq_trans eq_refl
                        (ap (fun x => tSumElim x s1 s2 s3 s4 s5) H0))
                     (ap (fun x => tSumElim t0 x s2 s3 s4 s5) H1))
                  (ap (fun x => tSumElim t0 t1 x s3 s4 s5) H2))
               (ap (fun x => tSumElim t0 t1 t2 x s4 s5) H3))
            (ap (fun x => tSumElim t0 t1 t2 t3 x s5) H4))
         (ap (fun x => tSumElim t0 t1 t2 t3 t4 x) H5)).
Qed.

Lemma congr_tEl {s0 : term} {t0 : term} (H0 : s0 = t0) : tEl s0 = tEl t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tEl x) H0)).
Qed.

Lemma congr_cU {s0 : nat} {s1 : nat} {t0 : nat} {t1 : nat} (H0 : s0 = t0)
  (H1 : s1 = t1) : cU s0 s1 = cU t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => cU x s1) H0))
         (ap (fun x => cU t0 x) H1)).
Qed.

Lemma congr_cNat {s0 : nat} {t0 : nat} (H0 : s0 = t0) : cNat s0 = cNat t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => cNat x) H0)).
Qed.

Lemma congr_cEmpty {s0 : nat} {t0 : nat} (H0 : s0 = t0) :
  cEmpty s0 = cEmpty t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => cEmpty x) H0)).
Qed.

Lemma congr_cProd {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : cProd s0 s1 = cProd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => cProd x s1) H0))
         (ap (fun x => cProd t0 x) H1)).
Qed.

Lemma congr_cSig {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : cSig s0 s1 = cSig t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => cSig x s1) H0))
         (ap (fun x => cSig t0 x) H1)).
Qed.

Lemma congr_cId {s0 : term} {s1 : term} {s2 : term} {t0 : term} {t1 : term}
  {t2 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  cId s0 s1 s2 = cId t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => cId x s1 s2) H0))
            (ap (fun x => cId t0 x s2) H1))
         (ap (fun x => cId t0 t1 x) H2)).
Qed.

Lemma congr_cUnit {s0 : nat} {t0 : nat} (H0 : s0 = t0) : cUnit s0 = cUnit t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => cUnit x) H0)).
Qed.

Lemma congr_cBool {s0 : nat} {t0 : nat} (H0 : s0 = t0) : cBool s0 = cBool t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => cBool x) H0)).
Qed.

Lemma congr_cSum {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : cSum s0 s1 = cSum t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => cSum x s1) H0))
         (ap (fun x => cSum t0 x) H1)).
Qed.

Lemma congr_cLift {s0 : term} {t0 : term} (H0 : s0 = t0) :
  cLift s0 = cLift t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => cLift x) H0)).
Qed.

Lemma congr_tInd {s0 : nat} {s1 : list term} {s2 : list term} {t0 : nat}
  {t1 : list term} {t2 : list term} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) : tInd s0 s1 s2 = tInd t0 t1 t2.
Proof.
now destruct H0, H1, H2.
Qed.

Lemma congr_tCon {s0 : nat} {s1 : nat} {s2 : list term} {s3 : list term}
  {t0 : nat} {t1 : nat} {t2 : list term} {t3 : list term} (H0 : s0 = t0)
  (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) :
  tCon s0 s1 s2 s3 = tCon t0 t1 t2 t3.
Proof.
now destruct H0, H1, H2, H3.
Qed.

Lemma congr_tElim {s0 : nat} {s1 : list term} {s2 : term} {s3 : list term}
  {s4 : list term} {s5 : term} {t0 : nat} {t1 : list term} {t2 : term}
  {t3 : list term} {t4 : list term} {t5 : term} (H0 : s0 = t0)
  (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) (H4 : s4 = t4)
  (H5 : s5 = t5) : tElim s0 s1 s2 s3 s4 s5 = tElim t0 t1 t2 t3 t4 t5.
Proof.
now destruct H0, H1, H2, H3, H4, H5.
Qed.

(** The three laws of [List.map] by which the laws of renaming and
    substitution meet the family forms' lists of terms. Each is a
    transparent fixpoint over the list, its hypothesis applied only to
    the list's elements, so that a law's [Fixpoint] on terms may pass
    itself as the hypothesis and stay structural. *)
Definition map_ext_eq {A B : Type} {f g : A -> B}
  (H : forall x, f x = g x) : forall l, List.map f l = List.map g l :=
  fix go l := match l as l0 return List.map f l0 = List.map g l0 with
    | nil => eq_refl
    | cons x l0 => f_equal2 cons (H x) (go l0)
    end.

Definition map_id_eq {A : Type} {f : A -> A} (H : forall x, f x = x) :
  forall l, List.map f l = l :=
  fix go l := match l as l0 return List.map f l0 = l0 with
    | nil => eq_refl
    | cons x l0 => f_equal2 cons (H x) (go l0)
    end.

Definition map_comp_eq {A B C : Type} {f : A -> B} {g : B -> C}
  {h : A -> C} (H : forall x, g (f x) = h x) :
  forall l, List.map g (List.map f l) = List.map h l :=
  fix go l :=
    match l as l0 return List.map g (List.map f l0) = List.map h l0 with
    | nil => eq_refl
    | cons x l0 => f_equal2 cons (H x) (go l0)
    end.

Lemma upRen_term_term (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined. (* computes: an operation on substitutions, applied in terms *)

Fixpoint ren_term (xi_term : nat -> nat) (s : term) {struct s} : term :=
  match s with
  | tRel s0 => tRel (xi_term s0)
  | tSort s0 => tSort s0
  | tProd s0 s1 =>
      tProd (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tLambda s0 s1 =>
      tLambda (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tApp s0 s1 => tApp (ren_term xi_term s0) (ren_term xi_term s1)
  | tNat => tNat
  | tZero => tZero
  | tSucc s0 => tSucc (ren_term xi_term s0)
  | tNatElim s0 s1 s2 s3 =>
      tNatElim (ren_term (upRen_term_term xi_term) s0) (ren_term xi_term s1)
        (ren_term xi_term s2) (ren_term xi_term s3)
  | tEmpty => tEmpty
  | tEmptyElim s0 s1 =>
      tEmptyElim (ren_term (upRen_term_term xi_term) s0)
        (ren_term xi_term s1)
  | tSig s0 s1 =>
      tSig (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tPair s0 s1 s2 s3 =>
      tPair (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
        (ren_term xi_term s2) (ren_term xi_term s3)
  | tFst s0 => tFst (ren_term xi_term s0)
  | tSnd s0 => tSnd (ren_term xi_term s0)
  | tId s0 s1 s2 =>
      tId (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2)
  | tRefl s0 s1 => tRefl (ren_term xi_term s0) (ren_term xi_term s1)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      tIdElim (ren_term xi_term s0) (ren_term xi_term s1)
        (ren_term (upRen_term_term (upRen_term_term xi_term)) s2)
        (ren_term xi_term s3) (ren_term xi_term s4) (ren_term xi_term s5)
  | tUnit => tUnit
  | tTt => tTt
  | tBool => tBool
  | tTrue => tTrue
  | tFalse => tFalse
  | tBoolElim s0 s1 s2 s3 =>
      tBoolElim (ren_term (upRen_term_term xi_term) s0) (ren_term xi_term s1)
        (ren_term xi_term s2) (ren_term xi_term s3)
  | tSum s0 s1 => tSum (ren_term xi_term s0) (ren_term xi_term s1)
  | tInl s0 s1 s2 =>
      tInl (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2)
  | tInr s0 s1 s2 =>
      tInr (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2)
  | tSumElim s0 s1 s2 s3 s4 s5 =>
      tSumElim (ren_term xi_term s0) (ren_term xi_term s1)
        (ren_term (upRen_term_term xi_term) s2)
        (ren_term (upRen_term_term xi_term) s3)
        (ren_term (upRen_term_term xi_term) s4) (ren_term xi_term s5)
  | tEl s0 => tEl (ren_term xi_term s0)
  | cU s0 s1 => cU s0 s1
  | cNat s0 => cNat s0
  | cEmpty s0 => cEmpty s0
  | cProd s0 s1 =>
      cProd (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | cSig s0 s1 =>
      cSig (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | cId s0 s1 s2 =>
      cId (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2)
  | cUnit s0 => cUnit s0
  | cBool s0 => cBool s0
  | cSum s0 s1 => cSum (ren_term xi_term s0) (ren_term xi_term s1)
  | cLift s0 => cLift (ren_term xi_term s0)
  | tInd s0 s1 s2 =>
      tInd s0 (List.map (ren_term xi_term) s1)
        (List.map (ren_term xi_term) s2)
  | tCon s0 s1 s2 s3 =>
      tCon s0 s1 (List.map (ren_term xi_term) s2)
        (List.map (ren_term xi_term) s3)
  | tElim s0 s1 s2 s3 s4 s5 =>
      tElim s0 (List.map (ren_term xi_term) s1) (ren_term xi_term s2)
        (List.map (ren_term xi_term) s3) (List.map (ren_term xi_term) s4)
        (ren_term xi_term s5)
  end.
