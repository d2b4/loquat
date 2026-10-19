(** Reducibility of neutral types of D2-W, of terms at neutral
    types, and of neutral terms at any type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Ne.v at commit 9ca549d. The
    records and the lemma NeNf.conv_ are generic over the terms and
    come from LibLogRel.LogRelNe, which this file re-exports; the
    record neRedTy is named here for this system's universe. The access to weak-head normal forms of the
    reducibility of types and terms is generic too and comes from
    LibLogRel.LogRelWhRedTy and LibLogRel.LogRelWhRedTm, which
    Prelude.v re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude,
    LibLogRel.LogRelNe, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude.
From Loquat.LibLogRel Require Export LogRelNe.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of neutral types *)

(** The record is generic over the terms and comes from
    LibLogRel.LogRelNe; it is named here for this system's universe. *)
Notation neRedTy := (LogRelNe.neRedTy.neRedTy (term := term) (U := U)).

Notation "[ Γ ||-ne A ≅ B ]" := (neRedTy Γ A B).

Notation "[ Γ ||-ne t ≅ u : A | R ] " := (neRedTmEq (Γ:=Γ) (A:=A) R t u).

(** ** Reducibility of neutrals at an arbitrary type *)

Notation "[ Γ ||-NeNf k ≅ l : A ]" := (NeNf.RedTmEq Γ A k l) (at level 0, Γ, k, l, A at level 50).
