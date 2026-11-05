(** Validity of Π types of D2-W, as types and as terms of the
    universe, and of their congruence.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Pi.v at commit 9ca549d. The lemmas
    are generic over the terms and come from LibLogRel.ValidityIntroPi,
    which this file re-exports; PiValidU, a headline theorem, is
    restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Poly,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Pi,
    MLTTSigmaId_WeakJ.Validity.Validity,
    MLTTSigmaId_WeakJ.Validity.Induction,
    MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.IrrelevancePER,
    MLTTSigmaId_WeakJ.Validity.Properties,
    MLTTSigmaId_WeakJ.Validity.Escape,
    MLTTSigmaId_WeakJ.Validity.Introductions.Universe,
    MLTTSigmaId_WeakJ.Validity.Introductions.Poly,
    MLTTSigmaId_WeakJ.Validity.ValidityTactics,
    LibLogRel.ValidityIntroPi, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Import Poly Pi.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe Poly.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import ValidityTactics.

From Loquat.LibLogRel Require Export ValidityIntroPi.

Set Universe Polymorphism.

Lemma PiValidU `{GenericTypingProperties} {Γ Γ' F F' G G'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VF : [ Γ ||-v< one > F ≅ F' | VΓ ])
  (VΓF := validSnoc VΓ VF)
  (VU : [ Γ ||-v< one > U | VΓ ])
  (VU' : [ Γ ,, F ||-v< one > U | VΓF ])
  (VFU : [ Γ ||-v< one > F ≅ F' : U | VΓ | VU ])
  (VGU : [ Γ ,, F ||-v< one > G ≅ G' : U | VΓF | VU' ]) :
  [ Γ ||-v< one > tProd F G ≅ tProd F' G' : U | VΓ | UValid VΓ ].
Proof. exact (ValidityIntroPi.PiValidU VΓ VF VU VU' VFU VGU). Qed.
