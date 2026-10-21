(** Substitution in D5's validity: substitutions related by a valid
    context extend by reducibly equal heads and lift under a binder,
    and substituting valid terms into valid types and terms gives valid
    types and terms.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d (consSubst,
    liftSubst', substS, substSTm), for D5's validity.

    The file is D3's MLTTUniverses.Validity.Substitution,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Irrelevance, .Conversion,
    .Neutral, MLTTTarget.Validity.Validity, .Properties, .Escape,
    .Structural.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Conversion Neutral.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Escape Structural.

Section Substitution.
  Context `{GenericTypingProperties}.

  (** ** Extending and lifting related substitutions *)

  (** Related substitutions extended by reducibly equal heads, at any
      level, are related by the extended context. *)
  Lemma VCtx_scons {Γ A S S' Δ σ σ' l t t'} :
    VCtx (Γ ,, A) S' -> VCtx Γ S -> S Δ σ σ' ->
    [Δ ||-<l> t ≅ t' : A[σ]] -> S' Δ (t .: σ) (t' .: σ').
  Proof.
    intros h' h hσ ht.
    inversion h' as [|Γ0 A0 l0 S0 S1 h0 hA0 hS0]; subst.
    pose proof (proj1 (VCtx_irrel h h0 _ _ _) hσ) as hσ0.
    apply hS0; split; [exact hσ0|]; cbn.
    exact (RedTmEq_level ht (RedTyEq_refl_l (hA0 _ _ _ hσ0))).
  Qed.

  (** Related substitutions lift under a binder of the context. *)
  Lemma VCtx_up {Γ A S S' Δ σ σ'} :
    VCtx (Γ ,, A) S' -> VCtx Γ S -> S Δ σ σ' ->
    inhabited ([|- Δ ,, A[σ]]) /\
    S' (Δ ,, A[σ]) (up_term_term σ) (up_term_term σ').
  Proof.
    intros h' h hσ.
    inversion h' as [|Γ0 A0 l0 S0 S1 h0 hA0 hS0]; subst.
    pose proof (proj1 (VCtx_irrel h h0 _ _ _) hσ) as hσ0.
    destruct (VCtx_wf h0 hσ0) as [wfΔ].
    destruct (escape_RedTyEq (hA0 _ _ _ hσ0)) as [[tyA _ _]].
    assert (wfΔA : [|- Δ ,, A[σ]]) by (apply wfc_cons; assumption).
    split; [constructor; exact wfΔA|].
    pose proof (VCtx_wk (@wk1 Δ A[σ]) h0 wfΔA hσ0) as hσ1.
    pose proof (VCtx_ext (τ := ↑ >> up_term_term σ)
      (τ' := ↑ >> up_term_term σ') h0 hσ1
      (fun n => wk1_ren_on Δ A[σ] (σ n))
      (fun n => wk1_ren_on Δ A[σ] (σ' n))) as hup.
    apply hS0; split; [exact hup|].
    pose proof (RedTyEq_refl_l (hA0 _ _ _ (VCtx_refl_l h0 hup))) as hA1.
    replace A[↑ >> up_term_term σ] with A[σ]⟨↑⟩ in * by (now bsimpl).
    destruct (escape_RedTyEq hA1) as [[_ _ cA1]].
    exact (RedTmEq_var0 hA1 cA1 tyA).
  Qed.

  (** ** Substituting valid terms *)

  Theorem VTyEq_subst1 {l l' Γ A P Q n n'} :
    [Γ ,, A ||-v<l> P ≅ Q] -> [Γ ||-v<l'> n ≅ n' : A] ->
    [Γ ||-v<l> P[n..] ≅ Q[n'..]].
  Proof.
    intros [S' [h' hPQ]] [S [h hn]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hn _ _ _ hσ) as [_ hnσ].
    rewrite 2!singleSubstComm.
    exact (hPQ _ _ _ (VCtx_scons h' h hσ hnσ)).
  Qed.

  Theorem VTmEq_subst1 {l l' Γ A P t u n n'} :
    [Γ ,, A ||-v<l> t ≅ u : P] -> [Γ ||-v<l'> n ≅ n' : A] ->
    [Γ ||-v<l> t[n..] ≅ u[n'..] : P[n..]].
  Proof.
    intros [S' [h' htu]] hn.
    pose proof (VTmEq_trans hn (VTmEq_sym hn)) as hnn.
    destruct hn as [S [h hn]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hn _ _ _ hσ) as [_ hnσ].
    destruct (VTmEq_at hnn h _ _ _ hσ) as [_ hnnσ].
    rewrite !singleSubstComm; split.
    - exact (proj1 (htu _ _ _ (VCtx_scons h' h hσ hnnσ))).
    - exact (proj2 (htu _ _ _ (VCtx_scons h' h hσ hnσ))).
  Qed.

End Substitution.
