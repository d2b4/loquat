(** Validity of D5's pairs: pairs of valid components, annotated by
    types valid-convertible to the Σ type's parts, are valid, and so
    are the β rules of the projections.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (pairFstValid, pairSndValid, pairCongValid). Pairs take the
    annotations of D5's rule TermPairCong on each side, as abstractions
    do in Lambda.v, rather than the parts of their type.

    The file is D3's MLTTUniverses.Validity.Introductions.SigmaPair,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Reduction, .Conversion,
    MLTTTarget.LogicalRelation.Introductions.Sigma, .SigmaPair,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution, MLTTTarget.Validity.Introductions.Pi, .Sigma.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Reduction
  Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Sigma SigmaPair.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution.
From Loquat.MLTTTarget.Validity.Introductions Require Import Pi Sigma.

Section SigmaPair.
  Context `{GenericTypingProperties}.

  (** ** Pairs *)

  Theorem VTmEq_pair {l Γ A A' A'' B B' B'' a a' b b'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> A ≅ A''] ->
    [Γ ,, A ||-v<l> B ≅ B'] -> [Γ ,, A ||-v<l> B ≅ B''] ->
    [Γ ||-v<l> a ≅ a' : A] -> [Γ ||-v<l> b ≅ b' : B[a..]] ->
    [Γ ||-v<l> tPair A' B' a b ≅ tPair A'' B'' a' b' : tSig A B].
  Proof.
    intros hA' hA'' hB' hB'' ha hb.
    pose proof (VTyEq_trans (VTyEq_sym hA') hA'') as hA'A''.
    pose proof (VTyEq_trans (VTyEq_sym hB') hB'') as hB'B''.
    pose proof (VTyEq_sig hA' hB') as hΣ'.
    destruct (VTyEq_ctx hB') as [S' h'].
    destruct (VTyEq_ctx hA') as [S h]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    pose proof (VCtx_refl_l h hσ) as hσσ.
    split; [exact (VTyEq_at (VTyEq_refl_l hΣ') h _ _ _ hσ)|].
    (* The pair's own Σ types are reducibly convertible. *)
    assert (hΣ : [Δ ||-<l> tSig A'[σ] B'[up_term_term σ]
      ≅ tSig A''[σ'] B''[up_term_term σ']]).
    { apply (RedTyEq_sig wfΔ).
      - intros Δ' ρ wfΔ'.
        pose proof (VTyEq_at hA'A'' h _ _ _ (VCtx_wk ρ h wfΔ' hσ)); now bsimpl.
      - intros Δ' x y ρ wfΔ' hxy.
        pose proof (VCtx_wk ρ h wfΔ' hσσ) as hσρ.
        pose proof (VTyEq_at hA' h _ _ _ hσρ) as hAA'ρ.
        replace A'[σ]⟨ρ⟩ with A'[fun n => (σ n)⟨ρ⟩] in hxy by (now bsimpl).
        rewrite 2!up_subst_scons_wk.
        exact (VTyEq_at hB'B'' h' _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ)
          (RedTmEq_conv hAA'ρ hxy))). }
    destruct (VTmEq_at ha h _ _ _ hσ) as [_ haσ].
    destruct (VTmEq_at ha h _ _ _ hσσ) as [_ haσσ].
    destruct (VTmEq_at hb h _ _ _ hσ) as [_ hbσ].
    pose proof (VTyEq_at (VTyEq_sym hA') h _ _ _ hσσ) as hA'A.
    pose proof (VTyEq_at (VTyEq_sym hB') h' _ _ _
      (VCtx_scons h' h hσσ (RedTmEq_refl_l haσσ))) as hB'B.
    rewrite singleSubstComm' in hbσ.
    replace (B[up_term_term σ][a[σ]..]) with B[a[σ] .: σ] in hbσ by (now bsimpl).
    pose proof (RedTmEq_conv hB'B hbσ) as hbσ'.
    cbn; eapply RedTmEq_conv; [exact (VTyEq_at hΣ' h _ _ _ hσσ)|].
    rewrite subst_sig.
    eapply RedTmEq_pair; [exact hΣ|exact (RedTmEq_conv hA'A haσ)|].
    replace (B'[up_term_term σ][a[σ]..]) with B'[a[σ] .: σ] by (now bsimpl).
    exact hbσ'.
  Qed.

  (** ** β rules of the projections *)

  Theorem VTmEq_fst_beta {l Γ A B a b} :
    [Γ ,, A ||-v<l> B] -> [Γ ||-v<l> a : A] -> [Γ ||-v<l> b : B[a..]] ->
    [Γ ||-v<l> tFst (tPair A B a b) ≅ a : A].
  Proof.
    intros hB ha hb.
    destruct (VTyEq_ctx hB) as [S' h'].
    destruct (VTmEq_ctx ha) as [S h]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VTmEq_at ha h _ _ _ hσ) as [hAσ haσ].
    split; [exact hAσ|].
    pose proof (VCtx_refl_l h hσ) as hσσ.
    destruct (VCtx_up h' h hσσ) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hB h' _ _ _ hup)) as [[tyB _ _]].
    destruct (escape_RedTyEq (proj1 (VTmEq_at ha h _ _ _ hσσ))) as [[tyA _ _]].
    destruct (escape_RedTmEq haσ) as [[tya tya' _]].
    destruct (VTmEq_at hb h _ _ _ hσσ) as [_ hbσ].
    destruct (escape_RedTmEq hbσ) as [[tyb _ _]].
    rewrite singleSubstComm' in tyb.
    eapply RedTmEq_redSubst; [exact haσ| |apply redtm_refl, tya'].
    cbn; exact (redtm_fst_beta tyA tyB tya tyb).
  Qed.

  Theorem VTmEq_snd_beta {l Γ A B a b} :
    [Γ ,, A ||-v<l> B] -> [Γ ||-v<l> a : A] -> [Γ ||-v<l> b : B[a..]] ->
    [Γ ||-v<l> tSnd (tPair A B a b) ≅ b : B[(tFst (tPair A B a b))..]].
  Proof.
    intros hB ha hb.
    pose proof (VTmEq_conv (VTyEq_subst1 hB (VTmEq_fst_beta hB ha hb)) hb)
      as hb'.
    destruct (VTyEq_ctx hB) as [S' h'].
    destruct hb' as [S [h hb'σ]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hb'σ _ _ _ hσ) as [hTσ hbσ].
    split; [exact hTσ|].
    pose proof (VCtx_refl_l h hσ) as hσσ.
    destruct (VCtx_up h' h hσσ) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hB h' _ _ _ hup)) as [[tyB _ _]].
    destruct (VTmEq_at ha h _ _ _ hσσ) as [hAσ haσ].
    destruct (escape_RedTyEq hAσ) as [[tyA _ _]].
    destruct (escape_RedTmEq haσ) as [[tya _ _]].
    destruct (VTmEq_at hb h _ _ _ hσσ) as [_ hbσσ].
    destruct (escape_RedTmEq hbσσ) as [[tyb _ _]].
    destruct (escape_RedTmEq hbσ) as [[_ tyb' _]].
    rewrite singleSubstComm' in tyb.
    eapply RedTmEq_redSubst; [exact hbσ| |apply redtm_refl, tyb'].
    rewrite singleSubstComm'; cbn.
    exact (redtm_snd_beta tyA tyB tya tyb).
  Qed.

End SigmaPair.
