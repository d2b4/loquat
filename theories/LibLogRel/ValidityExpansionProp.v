(** Closure of validity under weak-head expansion on the left, for the
    Prop-valued logical relations of D3 and D5, generic over the terms and
    over the relation: a type or term whose substitutions reduce to those
    of a valid one is valid with it ([VTyEq_red_l_prop],
    [VTmEq_red_l_prop]). The relation's closure under a reduction on the
    left is a hypothesis, which each system proves of its own relation,
    with the laws that [VTyEq_at_prop] and [VTmEq_at_prop] take.
    Of the relation's laws, those of the class RedRelPER
    (LogRelPropLaws.v) are taken as that class.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d (redSubstValid).
    Moved here from D3's Validity/Expansion.v and its copy in MLTTTarget,
    with the terms, the relation and the reductions made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations ValidityProp ValidityStructuralProp
  LogRelPropLaws.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.
Import UnscopedNotations.

Section ValidityExpansionProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Context {RP : RedRelPER RedTyEq RedTmEq}.
  Hypothesis tm_level : forall {l l' Γ t u A},
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A.

  (** The reductions of types and of terms at a type, and the relation's
      closure under one on the left. *)
  Variable RedTy : list term -> term -> term -> Type.
  Variable RedTm : list term -> term -> term -> term -> Type.
  Hypothesis ty_red_l : forall {l Γ A A' B}, RedTyEq l Γ A B -> RedTy Γ A' A -> RedTyEq l Γ A' B.
  Hypothesis tm_red_l : forall {l Γ t t' u A},
    RedTmEq l Γ t u A A -> RedTm Γ t' t A -> RedTmEq l Γ t' u A A.

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation at_ty := (VTyEq_at_prop RedTyEq RedTmEq (@tm_level)).
  Local Notation at_tm := (VTmEq_at_prop RedTyEq RedTmEq (@tm_level)).

  Theorem VTyEq_red_l_prop {l Γ A A' B S} :
    VCtx Γ S -> VTyEq l Γ A B ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited (RedTy Δ A'[σ] A[σ])) ->
    VTyEq l Γ A' B.
  Proof.
    intros h hAB hred; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (hred _ _ _ hσ) as [r].
    exact (ty_red_l (at_ty hAB h _ _ _ hσ) r).
  Qed.

  Theorem VTmEq_red_l_prop {l Γ t t' u A S} :
    VCtx Γ S -> VTmEq l Γ t u A ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited (RedTm Δ t'[σ] t[σ] A[σ])) ->
    VTmEq l Γ t' u A.
  Proof.
    intros h htu hred; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (at_tm htu h _ _ _ hσ) as [hA htuσ]; split; [exact hA|].
    destruct (hred _ _ _ hσ) as [r].
    exact (tm_red_l htuσ r).
  Qed.

End ValidityExpansionProp.
