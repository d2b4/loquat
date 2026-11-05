(** Validity of η for functions in D2: η-expansion, and
    equality of functions that agree on a fresh variable.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d, from
    redtm_app_helper to the end. The lemmas are generic over the terms
    and come from LibLogRel.ValidityIntroEta, which this file
    re-exports; etaValid, a headline theorem, is restated here and
    proved by the library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId.LogicalRelation, MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.Validity.Validity, MLTTSigmaId.Validity.Induction,
    MLTTSigmaId.Validity.Irrelevance, MLTTSigmaId.Validity.IrrelevancePER,
    MLTTSigmaId.Validity.Properties, MLTTSigmaId.Validity.Escape,
    MLTTSigmaId.Validity.Introductions.Pi,
    MLTTSigmaId.Validity.Introductions.Application,
    MLTTSigmaId.Validity.Introductions.Var,
    MLTTSigmaId.Validity.ValidityTactics,
    MLTTSigmaId.Validity.Introductions.Lambda, LibLogRel.ValidityIntroEta.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll.
From Loquat.MLTTSigmaId Require Import LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId.Validity.Introductions Require Import Pi Application Var.
From Loquat.MLTTSigmaId.Validity Require Import ValidityTactics.
From Loquat.MLTTSigmaId.Validity.Introductions Require Import Lambda.

From Loquat.LibLogRel Require Export ValidityIntroEta.

Set Universe Polymorphism.

Section EtaValid.
Context `{GenericTypingProperties}.

Context {Γ F G l}
  {VΓ : [||-v Γ]}
  (VF : [Γ ||-v<l> F | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G | VΓF])
  (VΠFG := PiValid VΓ VF VG).

Lemma etaValid {f} (ρ := @wk1 Γ F)
  (Vf : [Γ ||-v<l> f : tProd F G | VΓ | VΠFG ]) :
  [Γ ||-v<l> (tLambda F (eta_expand f)) ≅ f : tProd F G | VΓ | VΠFG].
Proof. exact (ValidityIntroEta.etaValid VF VG Vf). Qed.

End EtaValid.
