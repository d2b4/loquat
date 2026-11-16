(** Canonical forms of D3, which with neutral terms make up the
    weak-head normal forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/NormalForms.v at commit 9ca549d. This file is its
    part after the uniqueness of witnesses, up to the renaming lemmas,
    but for its stacks of eliminators, which nothing here read.
    The canonical codes are written here.

    System: MLTTUniverses. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool.
From Equations Require Import Equations. (* for depelim *)
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTUniverses.AutoSubst Require Import Extra.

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
  | can_cU {l j} : isCanonical (cU l j)
  | can_cNat {l} : isCanonical (cNat l)
  | can_cEmpty {l} : isCanonical (cEmpty l)
  | can_cProd {a b} : isCanonical (cProd a b)
  | can_cSig {a b} : isCanonical (cSig a b)
  | can_cId {a x y} : isCanonical (cId a x y).

#[global] Hint Constructors isCanonical : gen_typing.
