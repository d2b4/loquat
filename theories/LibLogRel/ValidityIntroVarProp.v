(** Validity of variables, for the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: related
    substitutions send each variable of a valid context to reducibly
    equal terms at its type ([VCtx_var_prop]), so a variable is valid at
    its type, at the level at which the context's validity makes that
    type reducible ([VTmEq_var_prop]). Only the laws of substitution are
    used, so the relation needs no hypotheses.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Var.v at commit 9ca549d, by
    induction on the context's validity and on the variable's position.
    Moved here from D3's Validity/Introductions/Var.v and its copy in
    MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws ContextAccess.
Import UnscopedNotations.

Section ValidityIntroVarProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).
  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

  (** A type weakened by one variable, then substituted. *)
  Lemma shift_subst_prop (A : term) (σ : nat -> term) : A⟨↑⟩[σ] = A[↑ >> σ].
  Proof.
    rewrite ren_as_subst, subst_comp; apply subst_ext; intros n; unfold funcomp.
    rewrite subst_var; reflexivity.
  Qed.

  (** Related substitutions send each variable to reducibly equal terms
      at its type. *)
  Lemma VCtx_var_prop {Γ S n A} :
    VCtx Γ S -> in_ctx Γ n A ->
    exists l, forall Δ σ σ', S Δ σ σ' ->
      RedTyEq l Δ A[σ] A[σ'] /\ RedTmEq l Δ (σ n) (σ' n) A[σ] A[σ].
  Proof.
    intros h; revert n A; induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros n B hin; inversion hin as [? ? e|? d ? n' hin' e]; subst.
    - exists l; intros Δ σ σ' hσ; destruct (proj1 (hS' _ _ _) hσ) as [htl hhd].
      rewrite !shift_subst_prop; exact (conj (hA _ _ _ htl) hhd).
    - destruct (ih _ _ hin') as [l' hl']; exists l'; intros Δ σ σ' hσ.
      destruct (proj1 (hS' _ _ _) hσ) as [htl _].
      rewrite !shift_subst_prop; exact (hl' _ _ _ htl).
  Qed.

  (** A variable of a valid context is valid at its type. *)
  Theorem VTmEq_var_prop {Γ n A} :
    VCtxOk Γ -> in_ctx Γ n A -> exists l, VTmEq l Γ (ids n) (ids n) A.
  Proof.
    intros [S h] hin; destruct (VCtx_var_prop h hin) as [l hl].
    exists l, S; split; [exact h|]; intros Δ σ σ' hσ; rewrite !subst_var; exact (hl _ _ _ hσ).
  Qed.
End ValidityIntroVarProp.
