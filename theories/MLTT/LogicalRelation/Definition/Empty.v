(** Reducibility of the empty type of the MLTT core and of terms at it,
    which reduce to neutrals.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Empty.v at commit 9ca549d.
    The records are generic over the terms and come from
    LibLogRel.LogRelEmpty, which this file re-exports; they are named
    here for this system's empty type.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation.Definition.Prelude,
    MLTT.LogicalRelation.Definition.Ne,
    LibLogRel.LogRelEmpty, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll.
From Loquat.MLTT.LogicalRelation.Definition Require Import Prelude Ne.
From Loquat.LibLogRel Require Export LogRelEmpty.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of empty type *)

(** The records are generic over the terms and come from
    LibLogRel.LogRelEmpty; they are named here for this system's empty
    type. *)
Notation EmptyRedTy := (LogRelEmpty.EmptyRedTy.EmptyRedTy (term := term) (Empty := tEmpty)).
Notation EmptyRedTmEq :=
  (LogRelEmpty.EmptyRedTmEq.EmptyRedTmEq (term := term) (Empty := tEmpty)).

Module EmptyRedTy.
  Section EmptyRedTy.
  Context `{ta : tag} `{WfType ta} `{RedType ta}.

  Definition whredL {Γ A B} : EmptyRedTy Γ A B -> [Γ |- A ↘].
  Proof. intros []; econstructor; tea; constructor. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredR {Γ A B} : EmptyRedTy Γ A B -> [Γ |- B ↘].
  Proof. intros []; econstructor; tea; constructor. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  End EmptyRedTy.
End EmptyRedTy.

Notation "[ Γ ||-Empty A ≅ B ]" := (EmptyRedTy Γ A B) (at level 0, Γ, A at level 50).

#[program]
Instance WhRedTyEmptyRedTy `{GenericTypingProperties} {Γ} : WhRedTyRel Γ (EmptyRedTy Γ) :=
  {|
    whredtyL := fun A B RAB => EmptyRedTy.whredL RAB ;
    whredtyR := fun A B RAB => EmptyRedTy.whredR RAB ;
  |}.
Next Obligation. destruct h; gtyping. Qed.


Module EmptyRedTmEq.
Section EmptyRedTmEq.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta}.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Definition whredL {Γ t u} : EmptyRedTmEq Γ t u -> [Γ |- t ↘ tEmpty].
    Proof.
      intros []; econstructor; tea; unshelve eapply NeNf.whredL; cycle 3; tea.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    Definition whredR {Γ t u} : EmptyRedTmEq Γ t u -> [Γ |- u ↘ tEmpty].
    Proof.
      intros []; econstructor; tea; unshelve eapply NeNf.whredR; cycle 3; tea.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)
  End  Def.

End EmptyRedTmEq.
End EmptyRedTmEq.

Notation "[ Γ ||-Empty t ≅ u :Empty]" := (EmptyRedTmEq Γ t u).  (* (at level 0, Γ, t, u at level 50). *)

#[program]
Instance EmptyRedTmEqWhRed `{GenericTypingProperties} {Γ} : WhRedTmRel Γ tEmpty (EmptyRedTmEq Γ) :=
  {| whredtmL := fun t u Rtu => EmptyRedTmEq.whredL Rtu ;
    whredtmR := fun t u Rtu => EmptyRedTmEq.whredR Rtu |}.
Next Obligation.
  destruct h as [???? []].
  eapply convtm_convneu; tea; constructor.
Qed.
