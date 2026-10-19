(** Reducibility of Σ types of D2 and of terms at them: pairs and
    neutral terms whose projections are reducible, in every weakened
    context.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Sig.v at commit 9ca549d.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelSig, which this file re-exports; they are named
    here for this system's Σ, pairs and projections. The access to weak-head normal forms of
    the reducibility of terms at Σ types is generic too and comes from
    LibLogRel.LogRelWhRedTmHelper, which Helper.v re-exports.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation.Definition.Prelude,
    MLTTSigmaId.LogicalRelation.Definition.Poly,
    LibLogRel.LogRelSig, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll.
From Loquat.MLTTSigmaId.LogicalRelation.Definition Require Import Prelude Poly.
From Loquat.LibLogRel Require Export LogRelSig.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of dependent sum types *)

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelSig; they are named here for this system's Σ, pairs
    and projections. *)
Notation SigRedTyPack := (LogRelSig.SigRedTyPack (term := term) (Sig := tSig)).
Notation SigRedTyAdequate := (LogRelSig.SigRedTyAdequate (term := term) (Sig := tSig)).
Notation isLRPair := (LogRelSig.isLRPair (term := term) (Sig := tSig) (Pair := tPair)).
Notation SigRedTm :=
  (LogRelSig.SigRedTmEq.SigRedTm (term := term) (Sig := tSig) (Pair := tPair)).
Notation SigRedTmEq :=
  (LogRelSig.SigRedTmEq.SigRedTmEq (term := term) (Sig := tSig) (Pair := tPair)
    (Fst := tFst) (Snd := tSnd)).
