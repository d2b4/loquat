(** The cases of transitivity of the logical relation of D2-W for Σ
    types and identity types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, the
    sections transΣ and transId of its section TransitivityLemmas; the
    rest of that section is in
    MLTTSigmaId_WeakJ.LogicalRelation.TransitivityLemmas. The lemmas are generic
    over the terms and come from LibLogRel.LogRelTransitivityLemmasSigId,
    which this file re-exports; transLRΣ and transLRId, headline
    theorems, are restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Inversion, .TransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Inversion TransitivityLemmas.
From Loquat.LibLogRel Require Export LogRelTransitivityLemmasSigId.

Set Universe Polymorphism.

Section TransitivitySigId.
  Context `{GenericTypingProperties}.
  Context {Γ : context} {l1 l2 : TypeLevel} {A B C : term}.

  Section transΣ.
    Context (ΣAB : [Γ ||-Σ<l1> A ≅ B]) (ΣBC : [Γ ||-Σ<l2> B ≅ C])
      (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (ParamRedTy.domR ΣAB)⟨ρ⟩ ≅ C]),
        trans (PolyRed.shpRed ΣAB ρ h) RBC)
      (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
        (ha : [PolyRed.shpRed ΣAB ρ h | Δ ||- a ≅ b: _]) l2 C
        (RBC : [Δ ||-< l2 > (ParamRedTy.codR ΣAB) [b .: ρ >> tRel] ≅ C]),
        trans (PolyRed.posRed ΣAB ρ h ha) RBC)
      (eqdom : ParamRedTy.domL ΣBC = ParamRedTy.domR ΣAB)
      (eqcod : ParamRedTy.codL ΣBC = ParamRedTy.codR ΣAB).

    Definition transLRΣ : trans (LRSig' ΣAB) (LRSig' ΣBC).
    Proof. exact (LogRelTransitivityLemmasSigId.transLRΣ ΣAB ΣBC ihdom ihcod eqdom eqcod). Qed.

  End transΣ.

  Section transId.
  Context (IAB : [Γ ||-Id<l1> A ≅ B]) (IBC : [Γ ||-Id<l2> B ≅ C])
    (ihty: forall l2 C (RBC : [Γ ||-< l2 > IdRedTy.tyR IAB ≅ C]), trans (IdRedTy.tyRed IAB) RBC)
    (* (ihkr: forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (IdRedTy.tyR IAB)⟨ρ⟩ ≅ C]),
      trans (IdRedTy.tyKripke IAB ρ wfΔ) RBC) *)
    ( eqty: IdRedTy.tyL IBC = IdRedTy.tyR IAB )
    ( eqlhs: IdRedTy.lhsL IBC = IdRedTy.lhsR IAB )
    ( eqrhs: IdRedTy.rhsL IBC = IdRedTy.rhsR IAB ).

  Definition transLRId : trans (LRId' IAB) (LRId' IBC).
  Proof. exact (LogRelTransitivityLemmasSigId.transLRId IAB IBC ihty eqty eqlhs eqrhs). Qed.

  End transId.

End TransitivitySigId.
