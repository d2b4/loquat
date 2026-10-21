(** Reducible Π types of D5: the Π type of a reducible domain and
    codomain family, the domain of a reducible Π type, application of
    reducibly equal functions to reducibly equal arguments, and simple
    arrows.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Poly.v, Pi.v, Application.v
    and SimpleArr.v at commit 9ca549d: mkParamRedTy and LRPiPoly,
    codSubst and appcongTerm, ArrRedTy.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Pi,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.TransitivityCases, .Escape,
    .Irrelevance, .Symmetry, .Transitivity, .Weakening, .Reduction,
    .Neutral, .Inversion, .Conversion, .InstKripke.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import TransitivityCases
  Escape Irrelevance Symmetry Transitivity Weakening Reduction Neutral
  Inversion Conversion InstKripke.

Section Pi.
  Context `{GenericTypingProperties}.

  (** ** Π types *)

  (** The Π type of a domain reducible in every weakening, with a
      codomain reducible at every pair of reducibly equal arguments. *)
  Theorem RedTyEq_prod {l Γ F F' G G'} :
    [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> F⟨ρ⟩ ≅ F'⟨ρ⟩]) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> G[a .: (ρ >> tRel)] ≅ G'[b .: (ρ >> tRel)]]) ->
    [Γ ||-<l> tProd F G ≅ tProd F' G'].
  Proof.
    intros wfΓ hF hG.
    destruct (escape_RedTyEq (instKripke wfΓ hF)) as [[tyF tyF' cF]].
    destruct (escape_RedTyEq (instKripkeFam wfΓ hF hG)) as [[tyG _ cG]].
    destruct (escape_RedTyEq (instKripkeFam_at wfΓ hF hG tyF' ltac:(symmetry; exact cF)))
      as [[_ tyG' _]].
    pose (ΠA := Build_ParamRedTy tProd Γ (tProd F G) (tProd F' G') F F' G G'
      (redtywf_refl (wft_prod tyF tyG)) (redtywf_refl (wft_prod tyF' tyG'))
      tyF tyG tyF' tyG' cF (convty_prod tyF cF cG)).
    exists (PiRedTmEq ΠA (fun Δ ρ a b => [Δ ||-<l> a ≅ b : F⟨ρ⟩])
      (fun Δ ρ a b t u => [Δ ||-<l> t ≅ u : G[a .: (ρ >> tRel)]])).
    eapply LRPi; [| |apply RelEquiv_refl].
    - intros Δ ρ wfΔ; exact (RedTyEq_LogRel (hF Δ ρ wfΔ)).
    - intros Δ a b ρ wfΔ hab; exact (RedTyEq_LogRel (hG Δ a b ρ wfΔ hab)).
  Qed.

  (** ** Codomains at reducible arguments *)

  (** The domain of a reducible Π type. *)
  Theorem RedTyEq_prod_dom {l Γ F F' G G'} :
    [Γ ||-<l> tProd F G ≅ tProd F' G'] -> [Γ ||-<l> F ≅ F'].
  Proof.
    intros [R h].
    destruct (LogRel_prod_inv h) as [ΠA [RA [RB [_ [_ [hdom _]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΠA) whnf_tProd) as eR.
    injection eR as eDR eCR.
    pose proof (hdom Γ wk_id (wfc_wft (domTyL _ _ _ _ ΠA))) as hF.
    rewrite <- eDR, !wk_id_ren_on in hF; exists (RA Γ wk_id); exact hF.
  Qed.

  Theorem RedTyEq_cod_subst {l Γ F F' G G' u u'} :
    [Γ ||-<l> tProd F G ≅ tProd F' G'] -> [Γ ||-<l> u ≅ u' : F] ->
    [Γ ||-<l> G[u..] ≅ G'[u'..]].
  Proof.
    intros [R h] huu'.
    destruct (LogRel_prod_inv h) as [ΠA [RA [RB [_ [_ [hdom [hcod _]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΠA) whnf_tProd) as eR.
    injection eR as eDR eCR.
    destruct (escape_RedTmEq huu') as [[tyu _ _]].
    assert (wfΓ : [|- Γ]) by (eapply wfc_ty; exact tyu).
    pose proof (hdom Γ wk_id wfΓ) as hF; rewrite !wk_id_ren_on in hF.
    pose proof (hcod Γ u u' wk_id wfΓ (LogRel_irrel_tm huu' hF)) as hc.
    rewrite <- eCR in hc.
    replace (G[u .: (wk_id (Γ := Γ)) >> tRel]) with G[u..] in hc
      by (now bsimpl).
    replace (G'[u' .: (wk_id (Γ := Γ)) >> tRel]) with G'[u'..] in hc
      by (now bsimpl).
    exists (RB Γ wk_id u u'); exact hc.
  Qed.

  (** ** Application *)

  Theorem RedTmEq_app {l Γ F G t t' u u'} :
    [Γ ||-<l> t ≅ t' : tProd F G] -> [Γ ||-<l> u ≅ u' : F] ->
    [Γ ||-<l> tApp t u ≅ tApp t' u' : G[u..]].
  Proof.
    intros [R [h htt']] huu'.
    destruct (LogRel_prod_inv h) as [ΠA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΠA) whnf_tProd) as eR.
    injection eR as eDR eCR.
    apply hE in htt'; destruct htt' as [nfL nfR redt redt' _ _ _ eqApp].
    destruct (escape_RedTmEq huu') as [[tyu tyu' _]].
    assert (wfΓ : [|- Γ]) by (eapply wfc_ty; exact tyu).
    pose proof (hdom Γ wk_id wfΓ) as hF.
    rewrite <- eDR, !wk_id_ren_on in hF.
    pose proof (LogRel_irrel_tm huu' hF) as hu.
    pose proof (hcod Γ u u' wk_id wfΓ hu) as hc.
    pose proof (eqApp Γ u u' wk_id wfΓ hu) as happ.
    rewrite <- eCR in hc.
    replace (G[u .: (wk_id (Γ := Γ)) >> tRel]) with G[u..] in hc
      by (now bsimpl).
    replace (G[u' .: (wk_id (Γ := Γ)) >> tRel]) with G[u'..] in hc
      by (now bsimpl).
    rewrite !wk_id_ren_on in happ.
    pose proof (proj1 (LogRel_trans hc (LogRel_sym hc))) as hc'.
    destruct (escape hc) as [[_ _ cG]].
    unfold outTy in redt, redt'; rewrite eD, eC in redt, redt'.
    exists (RB Γ wk_id u u'); split; [exact hc'|].
    eapply (LogRel_redSubstTmEq hc' happ).
    - eapply redtm_app; [exact (tmr_wf_red redt)|exact tyu].
    - eapply redtm_conv; [eapply redtm_app; [exact (tmr_wf_red redt')|exact tyu']|].
      symmetry; exact cG.
  Qed.

  (** ** Simple arrows *)

  Theorem RedTyEq_arr {l Γ A A' B B'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> B ≅ B'] -> [Γ ||-<l> arr A B ≅ arr A' B'].
  Proof.
    intros hA hB.
    destruct (escape_RedTyEq hA) as [[tyA _ _]].
    apply RedTyEq_prod; [eapply wfc_wft; exact tyA| |].
    - intros Δ ρ wfΔ; exact (RedTyEq_wk ρ wfΔ hA).
    - intros Δ a b ρ wfΔ _.
      replace (B⟨↑⟩[a .: (ρ >> tRel)]) with B⟨ρ⟩
        by (bsimpl; now rewrite rinstInst'_term).
      replace (B'⟨↑⟩[b .: (ρ >> tRel)]) with B'⟨ρ⟩
        by (bsimpl; now rewrite rinstInst'_term).
      exact (RedTyEq_wk ρ wfΔ hB).
  Qed.

End Pi.
