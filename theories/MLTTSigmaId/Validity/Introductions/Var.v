(** Validity of variables in D2.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Var.v at commit 9ca549d. The lemmas
    are generic over the terms and come from LibLogRel.ValidityIntroVar,
    which this file re-exports; varnValid, a headline theorem, is
    restated here and proved by the library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId.LogicalRelation, MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.LogicalRelation.Introductions.Universe,
    MLTTSigmaId.Validity.Validity, MLTTSigmaId.Validity.Induction,
    MLTTSigmaId.Validity.Irrelevance,
    MLTTSigmaId.Validity.IrrelevancePER,
    MLTTSigmaId.Validity.Properties, MLTTSigmaId.Validity.Escape,
    LibLogRel.ValidityIntroVar.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll.
From Loquat.MLTTSigmaId Require Import LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.LogicalRelation.Introductions Require Import Universe.
From Loquat.MLTTSigmaId.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.

From Loquat.LibLogRel Require Export ValidityIntroVar.

Set Universe Polymorphism.

Lemma varnValid `{GenericTypingProperties} {Γ A n} (hin : in_ctx Γ n A) :
  forall l {Γ' A'} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v<l> A ≅ A' | VΓ]),
  [Γ ||-v<l> tRel n : _ | VΓ | VA ].
Proof. exact (ValidityIntroVar.varnValid hin). Qed.
