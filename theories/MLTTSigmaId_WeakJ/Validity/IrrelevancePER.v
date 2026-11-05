(** Validity in D2-W as partial equivalences: valid contexts,
    substitutions, types and terms are each a PER, and validity of types
    and terms is irrelevant to the witnesses it is stated over.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Irrelevance.v at commit 9ca549d, from perValid to
    the end. The instances and lemmas are generic over the terms and
    come from LibLogRel.ValidityIrrelevancePER, which this file
    re-exports; transValidTm, a headline theorem, is restated here and
    proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity,
    LibLogRel.ValidityIrrelevancePER, LibLogRel.PackedPER, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import PackedPER.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity.
From Loquat.LibLogRel Require Export ValidityIrrelevancePER.

Set Universe Polymorphism.

Lemma transValidTm `{GenericTypingProperties} {Γ Γ' Γ'' l A A' A'' t t' t''}
  {VΓ : [||-v Γ ≅ Γ']} (VΓ' : [||-v Γ' ≅ Γ'']) (VΓ'' : [||-v Γ ≅ Γ''])
  {VA : [Γ ||-v<l> A ≅ A' | VΓ]} (VA' : [_ ||-v<l> A' ≅ A'' | VΓ']) (VA'' : [_ ||-v<l> A ≅ A'' | VΓ'']) :
  [_ ||-v<l> t ≅ t' : _ | _ | VA] ->
  [_ ||-v<l> t' ≅ t'' : _ | _ | VA'] ->
  [_ ||-v<l> t ≅ t'' : _ | _ | VA''].
Proof. apply ValidityIrrelevancePER.transValidTm. Qed.

(** The library's instances are local; this system declares its own. *)

Instance perValid `{GenericTypingProperties} : PER (VAdequate VR).
Proof. exact ValidityIrrelevancePER.perValid. Defined. (* data: iperValidTy's type names this instance, which must unfold to the library's *)

Instance perSubst `{GenericTypingProperties} {Γ Γ'} (VΓ : [||-v Γ ≅ Γ'])
  {Δ} (wfΔ : [|- Δ]) : PER (VΓ.(VPack.eqSubst) _ wfΔ).
Proof. exact (ValidityIrrelevancePER.perSubst VΓ wfΔ). Qed.

Instance perValidTy `{GenericTypingProperties} {Γ Γ' l} (VΓ : [||-v Γ ≅ Γ']) :
  PER (typeValidity _ _ VΓ l).
Proof. exact (ValidityIrrelevancePER.perValidTy VΓ). Qed.

Instance iperValidTy `{GenericTypingProperties} l :
  IPER (VAdequate VR) (fun _ => term) (fun _ _ VΓ => typeValidity _ _ VΓ l).
Proof. exact (ValidityIrrelevancePER.iperValidTy l). Defined. (* data: a witness in Type; matches and projections on it reduce *)

Instance perValidTm `{GenericTypingProperties} {Γ Γ' l A A'} (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' | VΓ]) : PER (termEqValidity _ _ _ _ _ VΓ VA).
Proof. exact (ValidityIrrelevancePER.perValidTm VΓ VA). Qed.
