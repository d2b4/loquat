(** Reducibility of Π types of D2-W and of terms at them: functions
    whose applications to reducible arguments are reducible, in every
    weakened context.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Pi.v at commit 9ca549d.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelPi, which this file re-exports; they are named
    here for this system's Π, λ and application. The access to weak-head normal forms of
    the reducibility of terms at Π types is generic too and comes from
    LibLogRel.LogRelWhRedTmHelper, which Helper.v re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude,
    MLTTSigmaId_WeakJ.LogicalRelation.Definition.Poly,
    LibLogRel.LogRelPi, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Poly.
From Loquat.LibLogRel Require Export LogRelPi.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of product types *)

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelPi; they are named here for this system's Π, λ and
    application. *)
Notation PiRedTyPack := (LogRelPi.PiRedTyPack (term := term) (Prod := tProd)).
Notation PiRedTyAdequate := (LogRelPi.PiRedTyAdequate (term := term) (Prod := tProd)).
Notation isLRFun := (LogRelPi.isLRFun (term := term) (Prod := tProd) (Lam := tLambda)).
Notation PiRedTm :=
  (LogRelPi.PiRedTmEq.PiRedTm (term := term) (Prod := tProd) (Lam := tLambda)).
Notation PiRedTmEq :=
  (LogRelPi.PiRedTmEq.PiRedTmEq (term := term) (Prod := tProd) (Lam := tLambda)
    (App := tApp)).
