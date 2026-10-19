(** Reducibility of identity types of D2-W and of terms at them:
    reflexivity proofs of reducibly convertible terms, and neutral
    terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Id.v at commit 9ca549d.
    The records and IdPropEq are generic over the terms and come from
    LibLogRel.LogRelId, which this file re-exports; they are named here
    for this system's identity type and reflexivity.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude,
    MLTTSigmaId_WeakJ.LogicalRelation.Definition.Ne,
    LibLogRel.LogRelId, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Ne.
From Loquat.LibLogRel Require Export LogRelId.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Logical relation for Identity types *)

(** The records and IdPropEq are generic over the terms and come from
    LibLogRel.LogRelId; they are named here for this system's identity
    type and reflexivity. *)
Notation IdRedTyPack := (LogRelId.IdRedTyPack.IdRedTyPack (term := term) (Id := tId)).
Notation IdRedTyAdequate :=
  (LogRelId.IdRedTyPack.IdRedTyAdequate (term := term) (Id := tId)).
Notation IdPropEq :=
  (LogRelId.IdRedTmEq.IdPropEq (term := term) (Id := tId) (Refl := tRefl)).
Notation IdRedTmEq :=
  (LogRelId.IdRedTmEq.IdRedTmEq (term := term) (Id := tId) (Refl := tRefl)).

Module IdRedTmEq.
Section Def.
  Context `{GenericTypingProperties} {Γ : context} {A B : term}
    {IA : IdRedTyPack Γ A B}.

  Lemma IdPropEq_isId {t t'} : IdPropEq IA t t' -> isId t × isId t'.
  Proof.
    intros [|?? []]; split; constructor.
    all: eapply convneu_whne; eassumption + now symmetry.
  Defined.

  Definition whnfL {t u} : IdPropEq IA t u -> whnf t.
  Proof. intros []%IdPropEq_isId ; now eapply isId_whnf. Qed.

  Definition whnfR {t u} : IdPropEq IA t u -> whnf u.
  Proof. intros []%IdPropEq_isId ; now eapply isId_whnf. Qed.

  Definition whredL {t u} : IdRedTmEq IA t u -> [Γ |- t ↘ IdRedTyPack.outTy IA].
  Proof. intros []; econstructor; tea; now eapply whnfL. Defined.

  Definition whredR {t u} : IdRedTmEq IA t u -> [Γ |- u ↘ IdRedTyPack.outTy IA].
  Proof. intros []; econstructor; tea; now eapply whnfR. Defined.
End Def.
End IdRedTmEq.

Export IdRedTmEq(IdPropEq_isId).
