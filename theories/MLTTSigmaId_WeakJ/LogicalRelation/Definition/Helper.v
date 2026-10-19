(** Rebundled forms of the logical relation of D2-W that hide the
    separation of data and adequacy, and access to weak-head normal
    forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Helper.v at commit 9ca549d. The
    rebundled records PolyRed and ParamRedTy, PiRedTy, SigRedTy, LRPi'
    and LRSig' are generic over the terms and come from
    LibLogRel.LogRelHelper, which this file re-exports. The access to
    weak-head normal forms of the reducibility of Π, Σ and identity
    types is generic too and comes from LibLogRel.LogRelWhRedTyHelper,
    which this file re-exports; that for terms at Σ types and identity
    types is in MLTTSigmaId_WeakJ.LogicalRelation.Definition.HelperSigId,
    and that for terms at the universe, URedTmEqWhRedRel, is in
    LibLogRel.LogRelWhRedTm.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude, .Ne,
    .Universe, .Poly, .Pi, .Sig, .Nat, .Empty, .Id, .Def,
    LibLogRel.LogRelHelper, LibLogRel.LogRelWhRedTyHelper, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Ne Universe Poly
  Pi Sig Nat Empty Id Def.
From Loquat.LibLogRel Require Export LogRelHelper LogRelWhRedTyHelper.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Lemma instKripke `{GenericTypingProperties} {Γ A B l} (wfΓ : [|-Γ])
  (h : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ B⟨ρ⟩]) : [Γ ||-<l> A ≅ B].
Proof.
  specialize (h Γ wk_id wfΓ); now rewrite 2!wk_id_ren_on in h.
Qed.

Notation "[ Γ ||-Π t ≅ u : A | ΠA ]" := (LogRelPi.PiRedTmEq.PiRedTmEq (term := term) (Prod := tProd) (Lam := tLambda)
  (App := tApp) (Γ:=Γ) (A:=A) t u (ParamRedTy.toPack ΠA)).
Notation "[ Γ ||-Σ t ≅ u : A | ΣA ]" := (LogRelSig.SigRedTmEq.SigRedTmEq (term := term) (Sig := tSig)
  (Pair := tPair) (Fst := tFst) (Snd := tSnd) (Γ:=Γ) (A:=A) t u (ParamRedTy.toPack ΣA)).

Module PiRedTy.
  Include ParamRedTyPack.
End PiRedTy.

Instance PiRedTmWhRed `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Π<l> A ≅ B])
  : WhRedTm Γ (outTyL ΠA) (PiRedTm ΠA) := fun t Rt => PiRedTmEq.whred Rt.

#[program]
Instance PiRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Π<l> A ≅ B])
  : WhRedTmRel Γ (outTyL ΠA) (PiRedTmEq ΠA) :=
  {| whredtmL := fun t u Rtu => PiRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => PiRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.
