(** Canonical forms of D5, which with neutral terms make up the
    weak-head normal forms, and stacks of eliminators.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/NormalForms.v at commit 9ca549d. This file is its
    part after the uniqueness of witnesses, up to the renaming lemmas.
    The canonical codes, the canonical forms of unit, booleans and
    sums, and decoding, lifts and the eliminators of booleans and sums
    as destructors, are written here.

    System: MLTTTarget. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics,
    MLTTTarget.AutoSubst.Extra, MLTTTarget.Syntax.Context,
    MLTTTarget.Syntax.NormalForms, Stdlib, Equations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool.
From Equations Require Import Equations. (* for depelim *)
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget.AutoSubst Require Import Extra.
From Loquat.MLTTTarget.Syntax Require Import Context NormalForms.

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
  | can_cSum {a b} : isCanonical (cSum a b).

#[global] Hint Constructors isCanonical : gen_typing.

Lemma can_whne_exclusive t : isCanonical t -> whne t -> False.
Proof.
  intros Hcan Hne.
  inversion Hcan ; subst ; inversion Hne.
Qed.

Lemma whnf_can_whne t : whnf t <~> isCanonical t + whne t.
Proof.
  split.
  - intros [].
    all: try solve [left ; now constructor | now right].
  - intros [[]|[]] ; now repeat constructor.
Qed.

Lemma not_can_whne t : whnf t -> ~ isCanonical t -> whne t.
Proof.
  intros []%whnf_can_whne ; eauto.
  now intros [].
Qed.

Lemma not_whne_can t : whnf t -> ~ whne t -> isCanonical t.
Proof.
  intros []%whnf_can_whne ; eauto.
  now intros [].
Qed.

(** ** Stacks *)
(** A representation of evaluation contexts as lists of destructors with a hole.
  Every neutral is a variable in an evaluation context; the decoding of a
  lift is not neutral, since it reduces. *)

Variant dest_entry : Type :=
| eEmptyElim (P : term)
| eNatElim (P : term) (hs hz : term)
| eApp (u : term)
| eFst
| eSnd
| eIdElim (A x P hr y : term)
| eBoolElim (P ht hf : term)
| eSumElim (A B P hl hr : term)
| eEl
| eLift.

Definition zip1 (t : term) (e : dest_entry) : term :=
match e with
  | eEmptyElim P => (tEmptyElim P t)
  | eNatElim P hs hz => (tNatElim P hs hz t)
  | eApp u => (tApp t u)
  | eFst => tFst t
  | eSnd => tSnd t
  | eIdElim A x P hr y => tIdElim A x P hr y t
  | eBoolElim P ht hf => tBoolElim P ht hf t
  | eSumElim A B P hl hr => tSumElim A B P hl hr t
  | eEl => tEl t
  | eLift => cLift t
end.

Definition stack := list dest_entry.

Fixpoint zip t (π : stack) :=
match π with
| nil => t
| cons s π => zip (zip1 t s) π
end.

Variant ty_entry : term -> Type :=
| eSort s : ty_entry (tSort s)
| eProd A B : ty_entry (tProd A B)
| eNat : ty_entry tNat
| eEmpty : ty_entry tEmpty
| eSig A B : ty_entry (tSig A B)
| eId A x y : ty_entry (tId A x y)
| eUnit : ty_entry tUnit
| eBool : ty_entry tBool
| eSum A B : ty_entry (tSum A B).

Variant nat_entry : term -> Type :=
| eZero : nat_entry tZero
| eSucc t : nat_entry (tSucc t).
