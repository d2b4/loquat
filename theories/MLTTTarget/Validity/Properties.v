(** Properties of the relation of a valid context of D5: two relations
    of one context are equivalent, the relation is a partial
    equivalence, and it is stable under pointwise equality and under
    weakening of the target context.

    Source: Written here, following McTT (Jang, Gaulin, Hu and Pientka,
    McTT: A Verified Kernel for a Proof Assistant, ICFP 2025) at commit
    2643df3, theories/Core/Semantic/PER/Lemmas.v: per_ctx_env_right_irrel
    and per_ctx_env_left_irrel (two relations of one context are
    equivalent), per_ctx_env_sym and per_ctx_env_trans, by induction on
    the context's validity. Pointwise equality and weakening of the
    target context are written here.

    The file is D3's MLTTUniverses.Validity.Properties,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Irrelevance, .Symmetry,
    .Transitivity, .Weakening, .Conversion,
    MLTTTarget.Validity.Validity.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance
  Symmetry Transitivity Weakening Conversion.
From Loquat.MLTTTarget.Validity Require Import Validity.

Section Properties.
  Context `{GenericTypingProperties}.

  (** Related substitutions go into a well-formed context. *)
  Lemma VCtx_wf {Γ S Δ σ σ'} :
    VCtx Γ S -> S Δ σ σ' -> inhabited ([|- Δ]).
  Proof.
    intros h; revert Δ σ σ'; induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros Δ σ σ' hσ.
    - exact (proj1 (hS Δ σ σ') hσ).
    - exact (ih _ _ _ (proj1 (proj1 (hS' Δ σ σ') hσ))).
  Qed.

  (** The relation holds of substitutions pointwise equal to related
      ones. *)
  Lemma VCtx_ext {Γ S Δ σ σ' τ τ'} :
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
        apply ext_term; intros n; exact (e (Nat.succ n)).
  Qed.

  (** Two relations of one context are equivalent. *)
  Lemma VCtx_irrel {Γ S S'} :
    VCtx Γ S -> VCtx Γ S' -> forall Δ σ σ', S Δ σ σ' <-> S' Δ σ σ'.
  Proof.
    intros h; revert S'; induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros S0 h0 Δ σ σ'; inversion h0 as [? hS0|? ? l0 T T' hT hA0 hT'];
      subst.
    - rewrite hS, hS0; reflexivity.
    - rewrite hS', hT'.
      split; intros [htl hhd]; split.
      + exact (proj1 (ih _ hT _ _ _) htl).
      + apply (RedTmEq_level hhd), (RedTyEq_refl_l (hA0 _ _ _
          (proj1 (ih _ hT _ _ _) htl))).
      + exact (proj2 (ih _ hT _ _ _) htl).
      + apply (RedTmEq_level hhd), (RedTyEq_refl_l (hA _ _ _
          (proj2 (ih _ hT _ _ _) htl))).
  Qed.

  (** The relation is a partial equivalence. *)
  Lemma VCtx_sym {Γ S Δ σ σ'} : VCtx Γ S -> S Δ σ σ' -> S Δ σ' σ.
  Proof.
    intros h; revert Δ σ σ'; induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros Δ σ σ' hσ.
    - apply hS; exact (proj1 (hS Δ σ σ') hσ).
    - apply hS'; destruct (proj1 (hS' Δ σ σ') hσ) as [htl hhd]; split.
      + exact (ih _ _ _ htl).
      + exact (RedTmEq_conv (RedTyEq_sym (hA _ _ _ htl)) (RedTmEq_sym hhd)).
  Qed.

  Lemma VCtx_trans {Γ S Δ σ σ' σ''} :
    VCtx Γ S -> S Δ σ σ' -> S Δ σ' σ'' -> S Δ σ σ''.
  Proof.
    intros h; revert Δ σ σ' σ'';
      induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros Δ σ σ' σ'' hσ hσ'.
    - apply hS; exact (proj1 (hS Δ σ σ') hσ).
    - apply hS'; destruct (proj1 (hS' Δ σ σ') hσ) as [htl hhd],
        (proj1 (hS' Δ σ' σ'') hσ') as [htl' hhd']; split.
      + exact (ih _ _ _ _ htl htl').
      + exact (RedTmEq_trans hhd (RedTmEq_conv (hA _ _ _ htl) hhd')).
  Qed.

  Lemma VCtx_refl_l {Γ S Δ σ σ'} : VCtx Γ S -> S Δ σ σ' -> S Δ σ σ.
  Proof. intros h hσ; exact (VCtx_trans h hσ (VCtx_sym h hσ)). Qed.

  (** The relation is stable under weakening of the target context. *)
  Lemma VCtx_wk {Γ S Δ Δ' σ σ'} (ρ : Δ' ≤ Δ) :
    VCtx Γ S -> [|- Δ'] -> S Δ σ σ' ->
    S Δ' (fun n => (σ n)⟨ρ⟩) (fun n => (σ' n)⟨ρ⟩).
  Proof.
    intros h wfΔ'; revert σ σ';
      induction h as [S hS|Γ A l S S' h ih hA hS']; intros σ σ' hσ.
    - apply hS; constructor; exact wfΔ'.
    - apply hS'; destruct (proj1 (hS' Δ σ σ') hσ) as [htl hhd]; split.
      + exact (ih _ _ htl).
      + pose proof (RedTmEq_wk ρ wfΔ' hhd) as hw; cbn.
        replace A[↑ >> fun n => (σ n)⟨ρ⟩] with A[↑ >> σ]⟨ρ⟩;
          [exact hw|now bsimpl].
  Qed.

End Properties.
