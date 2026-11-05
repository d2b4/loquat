(** Validity of a type former with one parameter and one family, such
    as Π, from valid domain and codomain.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Poly.v at commit 9ca549d, without
    the unused equation eq_subst_1. The lemmas are generic over the
    terms and come from LibLogRel.ValidityIntroPoly, which this file
    re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Poly,
    MLTTSigmaId_WeakJ.Validity.Validity,
    MLTTSigmaId_WeakJ.Validity.Induction,
    MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.IrrelevancePER,
    MLTTSigmaId_WeakJ.Validity.Properties,
    MLTTSigmaId_WeakJ.Validity.Escape,
    MLTTSigmaId_WeakJ.Validity.Introductions.Universe,
    LibLogRel.ValidityIntroPoly, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Import Poly.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe.

From Loquat.LibLogRel Require Export ValidityIntroPoly.
