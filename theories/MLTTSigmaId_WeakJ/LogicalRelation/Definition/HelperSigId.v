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
    identity types and of terms at them comes from
    LibLogRel.LogRelWhRedTyHelper and LibLogRel.LogRelWhRedTmHelper,
    which Helper.v re-exports. The rest of that file is in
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

Module IdRedTy.

  Definition outTy `{GenericTypingProperties} {l Γ A B} (IA : IdRedTy Γ l A B) := IdRedTyPack.outTy (IdRedTy.toPack IA).

End IdRedTy.

Arguments IdRedTy.outTy _ /.
