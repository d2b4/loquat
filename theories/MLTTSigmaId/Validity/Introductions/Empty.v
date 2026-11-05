(** Validity of the empty type of D2 and of its eliminator.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Empty.v at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.ValidityIntroEmpty, which this file re-exports;
    emptyElimValid, a headline theorem, is restated here and proved by
    the library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId.LogicalRelation, MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.LogicalRelation.Introductions.Empty,
    MLTTSigmaId.Validity.Validity, MLTTSigmaId.Validity.Induction,
    MLTTSigmaId.Validity.Irrelevance, MLTTSigmaId.Validity.IrrelevancePER,
    MLTTSigmaId.Validity.Properties, MLTTSigmaId.Validity.Escape,
    MLTTSigmaId.Validity.Introductions.Universe,
    MLTTSigmaId.Validity.Introductions.Pi,
    MLTTSigmaId.Validity.Introductions.SimpleArr,
    MLTTSigmaId.Validity.Introductions.Var,
    MLTTSigmaId.Validity.Introductions.Application, Stdlib, LibLogRel.ValidityIntroEmpty.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll.
From Loquat.MLTTSigmaId Require Import LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.LogicalRelation.Introductions Require Import Empty.
From Loquat.MLTTSigmaId.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId.Validity.Introductions Require Import Universe Pi SimpleArr Var Application.

From Loquat.LibLogRel Require Export ValidityIntroEmpty.

Set Universe Polymorphism.

Lemma emptyElimValid `{GenericTypingProperties} {Γ l P n n'}
    (VΓ : [||-v Γ])
    (VN := emptyValid (l:=l) VΓ)
    (VΓN := validSnoc VΓ VN)
    (VP : [Γ ,, tEmpty ||-v<l> P | VΓN])
    (Vn : [Γ ||-v<l> n ≅ n' : _ | VΓ | VN])
    (VPn := substS VP Vn):
    [Γ ||-v<l> tEmptyElim P n : _ | VΓ | VPn].
Proof. exact (ValidityIntroEmpty.emptyElimValid VΓ VP Vn). Qed.
