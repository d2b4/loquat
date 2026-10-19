(** Rebundled forms of the logical relation of D2-W for Σ types and
    identity types, hiding the separation of data and adequacy, and
    access to their weak-head normal forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Helper.v at commit 9ca549d, the
    parts for Σ types and identity types. The record IdRedTy, with
    IdRedTmEq, IdPropEq and LRId', is generic over the terms and comes
    from LibLogRel.LogRelHelperId, which this file re-exports, and the
    access to weak-head normal forms of the reducibility of Σ and
    identity types comes from LibLogRel.LogRelWhRedTyHelper, which
    Helper.v re-exports. The rest of that file is in
    MLTTSigmaId_WeakJ.LogicalRelation.Definition.Helper.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude, .Ne,
    .Universe, .Poly, .Pi, .Sig, .Nat, .Empty, .Id, .Def, .Helper,
    LibLogRel.LogRelHelperId, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Ne Universe Poly
  Pi Sig Nat Empty Id Def Helper.
From Loquat.LibLogRel Require Export LogRelHelperId.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Module SigRedTy.
  Include ParamRedTyPack.
End SigRedTy.

Instance SigRedTmWhRed `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Σ<l> A ≅ B])
  : WhRedTm Γ (outTyL ΠA) (SigRedTm ΠA) := fun t Rt => SigRedTmEq.whred Rt.

#[program]
Instance SigRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Σ<l> A ≅ B])
  : WhRedTmRel Γ (outTyL ΠA) (SigRedTmEq ΠA) :=
  {| whredtmL := fun t u Rtu => SigRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => SigRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module IdRedTy.

  Definition outTy `{GenericTypingProperties} {l Γ A B} (IA : IdRedTy Γ l A B) := IdRedTyPack.outTy (IdRedTy.toPack IA).

End IdRedTy.

Arguments IdRedTy.outTy _ /.

#[program]
Instance IdRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (IA : [Γ ||-Id<l> A ≅ B])
  : WhRedTmRel Γ (IdRedTy.outTy IA) (IdRedTmEq IA) :=
  {| whredtmL := fun t u Rtu => IdRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => IdRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.
