(** Validity for the Prop-valued logical relations of D3 and D5, generic
    over the terms and over the relation: a valid context carries a
    relation on pairs of substitutions into it ([VCtx]), and valid types
    and terms are reducibly convertible and equal under related
    substitutions ([VTyEq], [VTmEq]); the relation of a valid context
    goes into well-formed contexts, holds of substitutions pointwise
    equal to related ones, is a partial equivalence, is stable under
    weakening of the target context, and two relations of one context
    are equivalent. The relation's level change, symmetry,
    transitivity, conversion and weakening are hypotheses, which each
    system proves of its own relation.

    Source: Written here, following McTT (Jang, Gaulin, Hu and Pientka,
    McTT: A Verified Kernel for a Proof Assistant, ICFP 2025) at commit
    2643df3: theories/Core/Semantic/PER/Definitions.v, its per_ctx_env,
    theories/Core/Completeness/LogicalRelation/Definitions.v, its
    rel_exp_under_ctx, and theories/Core/Semantic/PER/Lemmas.v, its
    per_ctx_env_right_irrel, per_ctx_env_left_irrel, per_ctx_env_sym and
    per_ctx_env_trans. Moved here from D3's Validity/Validity.v and
    Validity/Properties.v and their copies in MLTTTarget, with the terms
    and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening.
Import UnscopedNotations.

Section ValidityProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** A relation on pairs of substitutions into the context of its first
      argument. *)
  Definition SubstRel := list term -> (nat -> term) -> (nat -> term) -> Prop.

  (** [VCtx Γ S]: [Γ] is valid, and [S] relates the substitutions
      that its validity relates. The empty context relates any two
      substitutions into a well-formed context; [A :: Γ] relates two
      substitutions when their tails are related and their heads are
      related at [A] under the left tail, [A] being reducible at some
      level under related tails. *)
  Inductive VCtx : list term -> SubstRel -> Prop :=
  | VCtxNil {S : SubstRel} :
      (forall Δ σ σ', S Δ σ σ' <-> inhabited ([|- Δ])) ->
      VCtx nil S
  | VCtxCons {Γ A l} {S S' : SubstRel} :
      VCtx Γ S ->
      (forall Δ σ σ', S Δ σ σ' -> RedTyEq l Δ A[σ] A[σ']) ->
      (forall Δ σ σ', S' Δ σ σ' <->
        S Δ (↑ >> σ) (↑ >> σ') /\ RedTmEq l Δ (σ 0) (σ' 0) A[↑ >> σ] A[↑ >> σ]) ->
      VCtx (A :: Γ) S'.

  (** Valid contexts, and reducibly convertible types and reducibly
      equal terms under related substitutions. *)
  Definition VCtxOk (Γ : list term) : Prop := exists S, VCtx Γ S.

  Definition VTyEq (l : nat) (Γ : list term) (A B : term) : Prop :=
    exists S, VCtx Γ S /\
      forall Δ σ σ', S Δ σ σ' -> RedTyEq l Δ A[σ] B[σ'].

  Definition VTmEq (l : nat) (Γ : list term) (t u A : term) : Prop :=
    exists S, VCtx Γ S /\
      forall Δ σ σ', S Δ σ σ' ->
        RedTyEq l Δ A[σ] A[σ'] /\ RedTmEq l Δ t[σ] u[σ'] A[σ] A[σ].

  (** The empty context is valid. *)
  Lemma valid_empty_prop : VCtxOk nil.
  Proof. exists (fun Δ _ _ => inhabited ([|- Δ])); constructor; reflexivity. Qed.

  (** ** The relation of a valid context *)

  (** Related substitutions go into a well-formed context. *)
  Lemma VCtx_wf_prop {Γ S Δ σ σ'} :
    VCtx Γ S -> S Δ σ σ' -> inhabited ([|- Δ]).
  Proof.
    intros h; revert Δ σ σ'; induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros Δ σ σ' hσ.
    - exact (proj1 (hS Δ σ σ') hσ).
    - exact (ih _ _ _ (proj1 (proj1 (hS' Δ σ σ') hσ))).
  Qed.

  (** The relation holds of substitutions pointwise equal to related
      ones. *)
  Lemma VCtx_ext_prop {Γ S Δ σ σ' τ τ'} :
    VCtx Γ S -> S Δ σ σ' ->
    (forall n, σ n = τ n) -> (forall n, σ' n = τ' n) -> S Δ τ τ'.
  Proof.
    intros h; revert Δ σ σ' τ τ';
      induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros Δ σ σ' τ τ' hσ e e'.
    - apply hS; exact (proj1 (hS Δ σ σ') hσ).
    - apply hS'; destruct (proj1 (hS' Δ σ σ') hσ) as [htl hhd]; split.
      + exact (ih _ _ _ _ _ htl (fun n => e (Nat.succ n)) (fun n => e' (Nat.succ n))).
      + rewrite <- e, <- e'.
        replace A[↑ >> τ] with A[↑ >> σ]; [exact hhd|].
        apply subst_ext; intros n; exact (e (Nat.succ n)).
  Qed.

  (** Below, the relation's laws. *)
  Hypothesis tm_level : forall {l l' Γ t u A},
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ),
    [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.

  (** Two relations of one context are equivalent. *)
  Lemma VCtx_irrel_prop {Γ S S'} :
    VCtx Γ S -> VCtx Γ S' -> forall Δ σ σ', S Δ σ σ' <-> S' Δ σ σ'.
  Proof.
    intros h; revert S'; induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros S0 h0 Δ σ σ'; inversion h0 as [? hS0|? ? l0 T T' hT hA0 hT'];
      subst.
    - rewrite hS, hS0; reflexivity.
    - rewrite hS', hT'.
      split; intros [htl hhd]; split.
      + exact (proj1 (ih _ hT _ _ _) htl).
      + apply (tm_level hhd), (ty_refl_l (hA0 _ _ _
          (proj1 (ih _ hT _ _ _) htl))).
      + exact (proj2 (ih _ hT _ _ _) htl).
      + apply (tm_level hhd), (ty_refl_l (hA _ _ _
          (proj2 (ih _ hT _ _ _) htl))).
  Qed.

  (** The relation is a partial equivalence. *)
  Lemma VCtx_sym_prop {Γ S Δ σ σ'} : VCtx Γ S -> S Δ σ σ' -> S Δ σ' σ.
  Proof.
    intros h; revert Δ σ σ'; induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros Δ σ σ' hσ.
    - apply hS; exact (proj1 (hS Δ σ σ') hσ).
    - apply hS'; destruct (proj1 (hS' Δ σ σ') hσ) as [htl hhd]; split.
      + exact (ih _ _ _ htl).
      + exact (tm_conv (ty_sym (hA _ _ _ htl)) (tm_sym hhd)).
  Qed.

  Lemma VCtx_trans_prop {Γ S Δ σ σ' σ''} :
    VCtx Γ S -> S Δ σ σ' -> S Δ σ' σ'' -> S Δ σ σ''.
  Proof.
    intros h; revert Δ σ σ' σ'';
      induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros Δ σ σ' σ'' hσ hσ'.
    - apply hS; exact (proj1 (hS Δ σ σ') hσ).
    - apply hS'; destruct (proj1 (hS' Δ σ σ') hσ) as [htl hhd],
        (proj1 (hS' Δ σ' σ'') hσ') as [htl' hhd']; split.
      + exact (ih _ _ _ _ htl htl').
      + exact (tm_trans hhd (tm_conv (hA _ _ _ htl) hhd')).
  Qed.

  Lemma VCtx_refl_l_prop {Γ S Δ σ σ'} : VCtx Γ S -> S Δ σ σ' -> S Δ σ σ.
  Proof. intros h hσ; exact (VCtx_trans_prop h hσ (VCtx_sym_prop h hσ)). Qed.

  (** The relation is stable under weakening of the target context. *)
  Lemma VCtx_wk_prop {Γ S Δ Δ' σ σ'} (ρ : Δ' ≤ Δ) :
    VCtx Γ S -> [|- Δ'] -> S Δ σ σ' ->
    S Δ' (fun n => (σ n)⟨ρ⟩) (fun n => (σ' n)⟨ρ⟩).
  Proof.
    intros h wfΔ'; revert σ σ';
      induction h as [S hS|Γ A l S S' h ih hA hS']; intros σ σ' hσ.
    - apply hS; constructor; exact wfΔ'.
    - apply hS'; destruct (proj1 (hS' Δ σ σ') hσ) as [htl hhd]; split.
      + exact (ih _ _ htl).
      + pose proof (tm_wk ρ wfΔ' hhd) as hw.
        replace A[↑ >> fun n => (σ n)⟨ρ⟩] with A[↑ >> σ]⟨ρ⟩; [exact hw|].
        change (A[↑ >> σ]⟨wk_to_ren ρ.(wk)⟩ = A[↑ >> fun n => (σ n)⟨wk_to_ren ρ.(wk)⟩]).
        rewrite ren_as_subst, subst_comp; apply subst_ext; intros n.
        symmetry; apply ren_as_subst.
  Qed.

End ValidityProp.

