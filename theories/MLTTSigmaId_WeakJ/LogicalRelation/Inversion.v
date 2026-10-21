(** Inversion of the logical relation of D2-W by the weak-head
    normal form of a type, and the weak-head reducts of reducible types
    and terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Induction.v at commit 9ca549d, its
    inversion principles. The inversion by the head of a weak-head
    normal type, invLRTyEqL, invLREqL, invLREqL_whred and
    invLREqL_whred', is generic over the terms and comes from
    LibLogRel.LogRelInversion, which this file re-exports with the
    instance of TypeHeadLaws that reads the head off this system's
    isType; the instances whredTyLR and whredTmLR and the lemma
    whredL_conv come from LibLogRel.LogRelEscape, also re-exported.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, LibLogRel.LogRelEscape,
    LibLogRel.LogRelInversion.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction.
From Loquat.LibLogRel Require Export LogRelEscape LogRelInversion.

Set Universe Polymorphism.

(** ** The head of a weak-head normal type *)

Definition tyHeadOf_term {A} (w : isType A) : TypeHead term :=
  match w with
  | UnivType => HeadU
  | @ProdType dom cod => HeadProd dom cod
  | NatType => HeadNat
  | EmptyType => HeadEmpty
  | @SigType dom cod => HeadSig dom cod
  | @IdType ty lhs rhs => HeadId ty lhs rhs
  | @NeType A _ => HeadNe A
  end.

#[export] Instance TypeHeadLaws_term : TypeHeadLaws isType whne.
Proof.
  unshelve econstructor; [exact @tyHeadOf_term | ..].
  - intros w; now rewrite (isType_uniq w UnivType).
  - intros ?? w; now rewrite (isType_uniq w ProdType).
  - intros w; now rewrite (isType_uniq w NatType).
  - intros w; now rewrite (isType_uniq w EmptyType).
  - intros ?? w; now rewrite (isType_uniq w SigType).
  - intros ??? w; now rewrite (isType_uniq w IdType).
  - intros ? ne w; now rewrite (isType_uniq w (NeType ne)).
Defined. (* data: a witness in Set; matches and projections on it reduce *)

(** ** Inversion principles at a type former *)

Section Inversions.
  Context `{GenericTypingProperties}.

  Lemma invLRU {Γ l B} : [Γ ||-<l> U ≅ B] -> [Γ ||-U<l> U ≅ B].
  Proof.
    intros lr; now destruct (invLREqL lr redIdAlg UnivType).
  Qed.

  Lemma invLRne {Γ l A B} : whne A -> [Γ ||-<l> A ≅ B] -> [Γ ||-ne A ≅ B].
  Proof.
    intros ne lr; now destruct (invLREqL lr redIdAlg (NeType ne)).
  Qed.

  Lemma invLRΠ {Γ l dom cod B} : [Γ ||-<l> tProd dom cod ≅ B] -> [Γ ||-Π<l> tProd dom cod ≅ B].
  Proof.
    intros lr; now destruct (invLREqL lr redIdAlg ProdType).
  Qed.

  Lemma invLRΣ {Γ l dom cod B} : [Γ ||-<l> tSig dom cod ≅ B] -> [Γ ||-Σ<l> tSig dom cod ≅ B].
  Proof.
    intros lr; now destruct (invLREqL lr redIdAlg SigType).
  Qed.

  Lemma invLRId {Γ l A x y B} : [Γ ||-<l> tId A x y ≅ B] -> [Γ ||-Id<l> tId A x y ≅ B].
  Proof.
    intros lr; now destruct (invLREqL lr redIdAlg IdType).
  Qed.

End Inversions.
