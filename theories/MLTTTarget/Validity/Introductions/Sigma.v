(** Validity of D5's Σ types: the Σ type of a valid domain and a
    codomain valid over it is valid, and so are the projections of
    valid terms of a Σ type and the code [cSig] of valid codes.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (SigValid, SigValidU, fstValid, sndValid). As for Π, D5's validity
    is not indexed by derivations, so the inversions validΣdom and
    validΣcod are not needed.

    The file is D3's MLTTUniverses.Validity.Introductions.Sigma,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Sigma,
    .Codes, MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution, MLTTTarget.Validity.Introductions.Pi.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Sigma Codes.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution.
From Loquat.MLTTTarget.Validity.Introductions Require Import Pi.

Section Sigma.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_sig {l Γ F F' G G'} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ,, F ||-v<l> G ≅ G'] ->
    [Γ ||-v<l> tSig F G ≅ tSig F' G'].
  Proof.
    intros [S [h hF]] [S' [h' hG]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    rewrite 2!subst_sig; apply (RedTyEq_sig wfΔ).
    - intros Δ' ρ wfΔ'.
      pose proof (hF _ _ _ (VCtx_wk ρ h wfΔ' hσ)); now bsimpl.
    - intros Δ' a b ρ wfΔ' hab.
      replace F[σ]⟨ρ⟩ with F[fun n => (σ n)⟨ρ⟩] in hab by (now bsimpl).
      rewrite 2!up_subst_scons_wk.
      exact (hG _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) hab)).
  Qed.

  (** ** Projections *)

  Theorem VTmEq_fst {l Γ F G p p'} :
    [Γ ||-v<l> p ≅ p' : tSig F G] -> [Γ ||-v<l> tFst p ≅ tFst p' : F].
  Proof.
    intros [S [h hp]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hp _ _ _ hσ) as [hΣ hpσ].
    rewrite subst_sig in hΣ, hpσ; cbn.
    exact (conj (RedTyEq_sig_dom hΣ) (RedTmEq_fst hpσ)).
  Qed.

  Theorem VTmEq_snd {l Γ F G p p'} :
    [Γ ||-v<l> p ≅ p' : tSig F G] ->
    [Γ ||-v<l> tSnd p ≅ tSnd p' : G[(tFst p)..]].
  Proof.
    intros hpp'.
    pose proof (VTmEq_trans hpp' (VTmEq_sym hpp')) as hpp.
    destruct hpp' as [S [h hp]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hp _ _ _ hσ) as [hΣ hpσ].
    destruct (VTmEq_at hpp h _ _ _ hσ) as [_ hppσ].
    rewrite subst_sig in hΣ, hpσ, hppσ; rewrite 2!singleSubstComm'; cbn.
    exact (conj (RedTyEq_sig_cod hΣ (RedTmEq_fst hppσ)) (RedTmEq_snd hpσ)).
  Qed.

  (** ** The code of Σ types *)

  Theorem VTmEq_cSig {l Γ j a a' b b'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ,, tEl a ||-v<l> b ≅ b' : U j] -> j < l ->
    [Γ ||-v<l> cSig a b ≅ cSig a' b' : U j].
  Proof.
    intros [S [h ha]] [S' [h' hb]] hj; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ]; cbn.
    split; [exact (RedTyEq_U wfΔ hj)|apply (RedTmEq_cSig wfΔ hj)].
    - intros Δ' ρ wfΔ'.
      destruct (ha _ _ _ (VCtx_wk ρ h wfΔ' hσ)) as [_ haρ]; revert haρ.
      now bsimpl.
    - intros Δ' t u ρ wfΔ' htu.
      replace (tEl a[σ])⟨ρ⟩ with (tEl a)[fun n => (σ n)⟨ρ⟩] in htu
        by (now bsimpl).
      rewrite 2!up_subst_scons_wk.
      exact (proj2 (hb _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) htu))).
  Qed.

End Sigma.
