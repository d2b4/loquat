(** Canonical forms of D5, which with neutral terms make up the
    weak-head normal forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/NormalForms.v at commit 9ca549d. This file is its
    part after the uniqueness of witnesses, up to the renaming lemmas,
    but for its stacks of eliminators, which nothing here read.
    The canonical codes and the canonical forms of unit, booleans and
    sums are written here.

    System: MLTTTarget. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool.
From Equations Require Import Equations. (* for depelim *)
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget.AutoSubst Require Import Extra.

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
