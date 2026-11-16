(** Properties of the relation of a valid context of D5: two relations of
    one context are equivalent, the relation is a partial equivalence,
    and it is stable under pointwise equality and under weakening of the
    target context. All are instances of LibLogRel's ValidityProp.v.

    Source: Written here, following McTT (Jang, Gaulin, Hu and Pientka,
    McTT: A Verified Kernel for a Proof Assistant, ICFP 2025) at commit
    2643df3, theories/Core/Semantic/PER/Lemmas.v: per_ctx_env_right_irrel
    and per_ctx_env_left_irrel (two relations of one context are
    equivalent), per_ctx_env_sym and per_ctx_env_trans, by induction on
    the context's validity. Pointwise equality and weakening of the
    target context are written here.

    The file is D3's MLTTUniverses.Validity.Properties, with its
    imports giving D5's terms and judgments, and with VCtx_wf, which
    D5's validity of unit, booleans and sums reads and D3, whose
    readers moved into LibLogRel, no longer states.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance
  Symmetry Transitivity Weakening Conversion.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityProp.

Section Properties.
  Context `{GenericTypingProperties}.

  (** Related substitutions go into a well-formed context. *)
  Lemma VCtx_wf {Γ S Δ σ σ'} :
    VCtx Γ S -> S Δ σ σ' -> inhabited ([|- Δ]).
  Proof. exact (ValidityProp.VCtx_wf_prop RedTyEq RedTmEq). Qed.

  (** The relation holds of substitutions pointwise equal to related
      ones. *)
  Lemma VCtx_ext {Γ S Δ σ σ' τ τ'} :
    VCtx Γ S -> S Δ σ σ' ->
    (forall n, σ n = τ n) -> (forall n, σ' n = τ' n) -> S Δ τ τ'.
  Proof. exact (ValidityProp.VCtx_ext_prop RedTyEq RedTmEq). Qed.

  (** Two relations of one context are equivalent. *)
  Lemma VCtx_irrel {Γ S S'} :
    VCtx Γ S -> VCtx Γ S' -> forall Δ σ σ', S Δ σ σ' <-> S' Δ σ σ'.
  Proof.
    exact (ValidityProp.VCtx_irrel_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ _ h h' => RedTmEq_level h h') (fun _ _ _ _ h => RedTyEq_refl_l h)).
  Qed.

  (** The relation is a partial equivalence. *)
  Lemma VCtx_sym {Γ S Δ σ σ'} : VCtx Γ S -> S Δ σ σ' -> S Δ σ' σ.
  Proof.
    exact (ValidityProp.VCtx_sym_prop RedTyEq RedTmEq (fun _ _ _ _ h => RedTyEq_sym h)
      (fun _ _ _ _ _ h => RedTmEq_sym h) (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h')).
  Qed.

  Lemma VCtx_trans {Γ S Δ σ σ' σ''} :
    VCtx Γ S -> S Δ σ σ' -> S Δ σ' σ'' -> S Δ σ σ''.
  Proof.
    exact (ValidityProp.VCtx_trans_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h') (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h')).
  Qed.

  Lemma VCtx_refl_l {Γ S Δ σ σ'} : VCtx Γ S -> S Δ σ σ' -> S Δ σ σ.
  Proof. intros h hσ; exact (VCtx_trans h hσ (VCtx_sym h hσ)). Qed.

  (** The relation is stable under weakening of the target context. *)
  Lemma VCtx_wk {Γ S Δ Δ' σ σ'} (ρ : Δ' ≤ Δ) :
    VCtx Γ S -> [|- Δ'] -> S Δ σ σ' ->
    S Δ' (fun n => (σ n)⟨ρ⟩) (fun n => (σ' n)⟨ρ⟩).
  Proof.
    exact (ValidityProp.VCtx_wk_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ _ ρ' w h => RedTmEq_wk ρ' w h) ρ).
  Qed.

End Properties.
