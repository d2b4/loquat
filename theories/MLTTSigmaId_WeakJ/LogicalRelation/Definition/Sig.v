(** Reducibility of Σ types of D2-W and of terms at them: pairs and
    neutral terms whose projections are reducible, in every weakened
    context.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Sig.v at commit 9ca549d.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelSig, which this file re-exports; they are named
    here for this system's Σ, pairs and projections.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude,
    MLTTSigmaId_WeakJ.LogicalRelation.Definition.Poly,
    LibLogRel.LogRelSig, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Poly.
From Loquat.LibLogRel Require Export LogRelSig.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of dependent sum types *)

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelSig; they are named here for this system's Σ, pairs
    and projections. *)
Notation SigRedTyPack := (LogRelSig.SigRedTyPack (term := term) (Sig := tSig)).
Notation SigRedTyAdequate := (LogRelSig.SigRedTyAdequate (term := term) (Sig := tSig)).
Notation isLRPair := (LogRelSig.isLRPair (term := term) (Sig := tSig) (Pair := tPair)).
Notation SigRedTm :=
  (LogRelSig.SigRedTmEq.SigRedTm (term := term) (Sig := tSig) (Pair := tPair)).
Notation SigRedTmEq :=
  (LogRelSig.SigRedTmEq.SigRedTmEq (term := term) (Sig := tSig) (Pair := tPair)
    (Fst := tFst) (Snd := tSnd)).

Module SigRedTmEq.

  Lemma whnf `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack Γ A B} {t} :
    forall (red : SigRedTm ΣA t), whnf (LogRelSig.SigRedTmEq.nf red).
  Proof.
    intros [? ? ispair]; simpl; destruct ispair; constructor; tea.
    now eapply convneu_whne.
  Qed.

  Definition whred `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack Γ A B} {t} :
    SigRedTm ΣA t -> [Γ |- t ↘  SigRedTyPack.outTy ΣA].
  Proof.
    intros [?? ispair]; econstructor; tea.
    destruct ispair; constructor; now eapply convneu_whne.
  Defined.

  Definition whredL `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack Γ A B} {t u} :
    SigRedTmEq ΣA t u -> [Γ |- t ↘  SigRedTyPack.outTy ΣA ].
  Proof. intros []; now eapply whred. Defined.

  Definition whredR `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack Γ A B} {t u} :
    SigRedTmEq ΣA t u -> [Γ |- u ↘  SigRedTyPack.outTy ΣA ].
  Proof. intros []; now eapply whred. Defined.

End SigRedTmEq.
