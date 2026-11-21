(** Canonical forms of D5-Ind, which with neutral terms make up the
    weak-head normal forms: D5's, with a family's former and its
    constructors.

    Source: Adapted from D5's file MLTTTarget/Syntax/NormalFormsCanonical.v,
    itself adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024) at commit 9ca549d,
    as D5's file's header and ledger row record. The family's cases are
    written here.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool.
From Equations Require Import Equations. (* for depelim *)
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import Extra.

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
