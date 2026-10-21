(** Reducibility of the type of natural numbers of the MLTT core and of
    terms at it, by a mutual induction on numerals and neutrals.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Nat.v at commit 9ca549d.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelNat, which this file re-exports; they are named
    here for this system's natural numbers.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation.Definition.Prelude,
    MLTT.LogicalRelation.Definition.Ne,
    LibLogRel.LogRelNat, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll.
From Loquat.MLTT.LogicalRelation.Definition Require Import Prelude Ne.
From Loquat.LibLogRel Require Export LogRelNat.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of natural number type *)

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelNat; they are named here for this system's natural
    numbers. *)
Notation NatRedTy := (LogRelNat.NatRedTy.NatRedTy (term := term) (Nat := tNat)).
Notation NatRedTmEq :=
  (LogRelNat.NatRedTmEq.NatRedTmEq (term := term) (Nat := tNat) (Zero := tZero)
    (Succ := tSucc)).
Notation NatPropEq :=
  (LogRelNat.NatRedTmEq.NatPropEq (term := term) (Nat := tNat) (Zero := tZero)
    (Succ := tSucc)).

Module NatRedTy.

  Section NatRedTy.
  Context `{ta : tag} `{WfType ta} `{RedType ta}.

  Definition whredL {Γ A B} : NatRedTy Γ A B -> [Γ |- A ↘].
  Proof. intros []; econstructor; tea; constructor. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredR {Γ A B} : NatRedTy Γ A B -> [Γ |- B ↘].
  Proof. intros []; econstructor; tea; constructor. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  End NatRedTy.

End NatRedTy.

Notation "[ Γ ||-Nat A ≅ B ]" := (NatRedTy Γ A B) (at level 0, Γ, A at level 50).

#[program]
Instance WhRedTyNatRedTy `{GenericTypingProperties} {Γ} : WhRedTyRel Γ (NatRedTy Γ) :=
  {|
    whredtyL := fun A B RAB => NatRedTy.whredL RAB ;
    whredtyR := fun A B RAB => NatRedTy.whredR RAB ;
  |}.
Next Obligation. destruct h; gtyping. Qed.


Module NatRedTmEq.
Section NatRedTmEq.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context}.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Lemma NatPropEq_isNat {t t' : term} :
      NatPropEq Γ t t' -> isNat t × isNat t'.
    Proof.
      intros [| |?? []]; split; constructor.
      all: eapply convneu_whne; eassumption + now symmetry.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    Definition whnfL {t u} : NatPropEq Γ t u -> whnf t.
    Proof. intros []%NatPropEq_isNat; now eapply isNat_whnf. Qed.

    Definition whnfR {t u} : NatPropEq Γ t u -> whnf u.
    Proof. intros []%NatPropEq_isNat; now eapply isNat_whnf. Qed.

    Definition whredL {t u} : NatRedTmEq Γ t u -> [Γ |- t ↘ tNat].
    Proof.
      intros []; econstructor; tea; now eapply whnfL.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    Definition whredR {t u} : NatRedTmEq Γ t u -> [Γ |- u ↘ tNat].
    Proof.
      intros []; econstructor; tea; now eapply whnfR.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

  End Def.

Let _NatRedEqInductionType :=
  ltac:(let ind := fresh "ind" in
      pose (ind := LogRelNat.NatRedTmEq._NatRedEqInduction (term := term)
        (Nat := tNat) (Zero := tZero) (Succ := tSucc) (Γ := Γ));
      let ind_ty := type of ind in
      exact ind_ty).

Let NatRedEqInductionType :=
  ltac: (let ind := eval cbv delta [_NatRedEqInductionType] zeta
    in _NatRedEqInductionType in
    let ind' := polymorphise ind in
  exact ind').

(* KM: looks like there is a bunch of polymorphic universes appearing there... *)
Lemma NatRedEqInduction : NatRedEqInductionType.
Proof.
  intros PRedEq PPropEq **; split;
    now apply (LogRelNat.NatRedTmEq._NatRedEqInduction PRedEq PPropEq).
Defined. (* computes: an eliminator, which reduces on constructors *)

End NatRedTmEq.
End NatRedTmEq.

Export NatRedTmEq(NatRedEqInduction, NatPropEq_isNat).

Notation "[ Γ ||-Nat t ≅ u :Nat]" := (NatRedTmEq Γ t u).  (* (at level 0, Γ, t, u, A, RA at level 50). *)

#[program]
Instance NatRedTmEqWhRed `{GenericTypingProperties} {Γ} : WhRedTmRel Γ tNat (NatRedTmEq Γ) :=
  {| whredtmL := fun t u Rtu => NatRedTmEq.whredL Rtu ;
    whredtmR := fun t u Rtu => NatRedTmEq.whredR Rtu |}.
Next Obligation.
  now destruct h.
Qed.
