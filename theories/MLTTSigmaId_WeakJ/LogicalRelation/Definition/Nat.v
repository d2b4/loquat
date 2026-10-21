(** Reducibility of the type of natural numbers of D2-W and of
    terms at it, by a mutual induction on numerals and neutrals.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Nat.v at commit 9ca549d.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelNat, which this file re-exports; they are named
    here for this system's natural numbers. The access to weak-head
    normal forms of the reducibility of types is generic too and comes
    from LibLogRel.LogRelWhRedTy, which Prelude.v re-exports, and that
    of terms from LibLogRel.LogRelWhRedTmHelper, which Helper.v
    re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude,
    MLTTSigmaId_WeakJ.LogicalRelation.Definition.Ne,
    LibLogRel.LogRelNat, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Ne.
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

Notation "[ Γ ||-Nat A ≅ B ]" := (NatRedTy Γ A B) (at level 0, Γ, A at level 50).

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
