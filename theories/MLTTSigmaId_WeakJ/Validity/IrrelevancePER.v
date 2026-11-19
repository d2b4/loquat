(** Irrelevance for validity in D2-W: valid substitutions do not depend
    on the witness of validity of their context; valid contexts,
    substitutions, types and terms are each a PER; and validity of types
    and terms is irrelevant to the witnesses it is stated over. With it,
    the tactic for validity, which closes a goal of valid context, type
    or term equality from the validity hypotheses by the PER tactic and
    irrelevance.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Irrelevance.v at commit 9ca549d. The instances and
    lemmas are generic over the terms and come from
    LibLogRel.ValidityIrrelevance (up to transValid) and
    LibLogRel.ValidityIrrelevancePER (from perValid to the end), which
    this file re-exports; transValid and transValidTm, headline
    theorems, are restated here and proved by the library's.
    The tactic comes from LogRel-Coq's
    theories/Validity/ValidityTactics.v at the same commit, up to its
    module Examples, by LibLogRel.ValidityTactics, which this file also
    re-exports; the instances of packed validity that the tactic
    resolves are local there, and declared here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import PackedPER.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Import ValidityDef.
From Loquat.LibLogRel Require Export ValidityIrrelevance ValidityIrrelevancePER ValidityTactics.

Set Universe Polymorphism.

Lemma transValid `{GenericTypingProperties} {Γ Γ' Γ''} :
  [||-v Γ ≅ Γ'] -> [||-v Γ' ≅ Γ''] -> [||-v Γ ≅ Γ''].
Proof. apply ValidityIrrelevance.transValid. Qed.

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

(** The tactic's instances of packed validity, local in the library too. *)

Instance packed_valid_tyPER `{GenericTypingProperties} l : PER (packed_valid_ty l).
Proof. exact (ValidityTactics.packed_valid_tyPER l). Defined. (* data: iperValidTm's type names this instance, which must unfold to the library's *)

Instance iperValidTm `{GenericTypingProperties} l :
  IPER (packed_valid_ty l) (fun _ => term) (fun _ _ VΓA t u => [_ ||-v<l> t ≅ u : _ | dfst VΓA | dsnd VΓA]).
Proof. exact (ValidityTactics.iperValidTm l). Defined. (* data: a witness in Type; matches and projections on it reduce *)

Instance packed_valid_tmPER `{GenericTypingProperties} l : PER (packed_valid_tm l).
Proof. exact (ValidityTactics.packed_valid_tmPER l). Qed.
