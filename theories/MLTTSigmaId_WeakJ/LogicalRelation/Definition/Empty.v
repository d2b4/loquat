(** Reducibility of the empty type of D2-W and of terms at it,
    which reduce to neutrals.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Empty.v at commit 9ca549d.
    The records are generic over the terms and come from
    LibLogRel.LogRelEmpty, which this file re-exports; they are named
    here for this system's empty type. The access to weak-head normal forms of the
    reducibility of types and terms is generic too and comes from
    LibLogRel.LogRelWhRedTy and LibLogRel.LogRelWhRedTm, which
    Prelude.v re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude,
    MLTTSigmaId_WeakJ.LogicalRelation.Definition.Ne,
    LibLogRel.LogRelEmpty, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Ne.
From Loquat.LibLogRel Require Export LogRelEmpty.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of empty type *)

(** The records are generic over the terms and come from
    LibLogRel.LogRelEmpty; they are named here for this system's empty
    type. *)
Notation EmptyRedTy := (LogRelEmpty.EmptyRedTy.EmptyRedTy (term := term) (Empty := tEmpty)).
Notation EmptyRedTmEq :=
  (LogRelEmpty.EmptyRedTmEq.EmptyRedTmEq (term := term) (Empty := tEmpty)).

Notation "[ Γ ||-Empty A ≅ B ]" := (EmptyRedTy Γ A B) (at level 0, Γ, A at level 50).

Notation "[ Γ ||-Empty t ≅ u :Empty]" := (EmptyRedTmEq Γ t u).  (* (at level 0, Γ, t, u at level 50). *)
