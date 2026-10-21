(** Reducibility of neutral types of the MLTT core, of terms at neutral
    types, and of neutral terms at any type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Ne.v at commit 9ca549d. The
    records and the lemma NeNf.conv_ are generic over the terms and
    come from LibLogRel.LogRelNe, which this file re-exports; the
    record neRedTy is named here for this system's universe.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation.Definition.Prelude,
    LibLogRel.LogRelNe, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll.
From Loquat.MLTT.LogicalRelation.Definition Require Import Prelude.
From Loquat.LibLogRel Require Export LogRelNe.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of neutral types *)

(** The record is generic over the terms and comes from
    LibLogRel.LogRelNe; it is named here for this system's universe. *)
Notation neRedTy := (LogRelNe.neRedTy.neRedTy (term := term) (U := U)).

Module neRedTy.

  Definition whredL `{GenericTypingProperties} {Γ : context} {A B : term} :
    neRedTy Γ A B -> [Γ |- A ↘ ].
  Proof. intros []; econstructor; tea; constructor; now eapply convneu_whne. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredR `{GenericTypingProperties} {Γ : context} {A B : term} :
    neRedTy Γ A B -> [Γ |- B ↘ ].
  Proof. intros []; econstructor; tea; constructor; eapply convneu_whne; now symmetry. Defined. (* data: a witness in Type; matches and projections on it reduce *)

End neRedTy.

Notation "[ Γ ||-ne A ≅ B ]" := (neRedTy Γ A B).

#[program]
Instance neRedTyWhRedTy `{GenericTypingProperties} {Γ} : WhRedTyRel Γ (neRedTy Γ) :=
  {| whredtyL := fun A B RAB => neRedTy.whredL RAB ;
     whredtyR := fun A B RAB => neRedTy.whredR RAB ;
  |}.
Next Obligation.
  destruct h.
  eapply convty_term, convtm_convneu; tea; constructor.
Qed.


Module neRedTmEq.

  Definition whredL `{GenericTypingProperties} {Γ : context} {t u A B : term} {R : [ Γ ||-ne A ≅ B]} :
    neRedTmEq R t u -> [Γ |- t ↘  R.(neRedTy.tyL)].
  Proof.  intros []; econstructor; tea; constructor; now eapply convneu_whne. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredR `{GenericTypingProperties} {Γ : context} {t u A B : term} {R : [ Γ ||-ne A ≅ B]} :
    neRedTmEq R t u -> [Γ |- u ↘  R.(neRedTy.tyL)].
  Proof. intros []; econstructor; tea; constructor; eapply convneu_whne; now symmetry. Defined. (* data: a witness in Type; matches and projections on it reduce *)

End neRedTmEq.

Notation "[ Γ ||-ne t ≅ u : A | R ] " := (neRedTmEq (Γ:=Γ) (A:=A) R t u).

#[program]
Instance neRedTmWhRedTm `{GenericTypingProperties} {Γ A B} (R : [Γ ||-ne A ≅ B]) : WhRedTmRel Γ (neRedTy.tyL R) (neRedTmEq R) :=
  {| whredtmL := fun t u Rtu => neRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => neRedTmEq.whredR Rtu ;
  |}.
Next Obligation.
  destruct h; cbn; eapply convtm_convneu; tea.
  destruct R; cbn in *; constructor; now eapply convneu_whne.
Qed.

(** ** Reducibility of neutrals at an arbitrary type *)

Module NeNf.

  Definition whredL `{GenericTypingProperties} {Γ : context} {t u A : term} :
    NeNf.RedTmEq Γ A t u -> [Γ |- t ↘  A].
  Proof.
    intros []; econstructor.
    1: now eapply redtmwf_refl.
    constructor; now eapply convneu_whne.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredR `{GenericTypingProperties} {Γ : context} {t u A : term} :
    NeNf.RedTmEq Γ A t u -> [Γ |- u ↘  A].
  Proof.
    intros []; econstructor.
    1: now eapply redtmwf_refl.
    constructor; eapply convneu_whne; now symmetry.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

End NeNf.

Notation "[ Γ ||-NeNf k ≅ l : A ]" := (NeNf.RedTmEq Γ A k l) (at level 0, Γ, k, l, A at level 50).


#[program]
Instance NeNfWhRedTm `{GenericTypingProperties} {Γ A} (posA : isPosType A) : WhRedTmRel Γ A (NeNf.RedTmEq Γ A) :=
  {| whredtmL := fun t u Rtu => NeNf.whredL Rtu ;
     whredtmR := fun t u Rtu => NeNf.whredR Rtu ;
  |}.
Next Obligation.
  destruct h; now eapply convtm_convneu.
Defined. (* data: a witness in Type; matches and projections on it reduce *)
