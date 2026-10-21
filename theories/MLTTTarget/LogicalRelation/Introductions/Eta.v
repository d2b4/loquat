(** Function extensionality in D5's logical relation: reducible
    functions whose applications to reducibly equal arguments are
    reducibly equal, in every weakening, are reducibly equal, so the
    η-expansion of a reducible function is reducibly equal to it.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (isLRFun_isWfFun, redtm_app_helper, ηeqEqTerm, etaValid), stated
    here for the relation rather than for validity, with the
    applications given at every pair of reducibly equal arguments.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Eta,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Irrelevance, .Symmetry,
    .Transitivity, .Weakening, .Reduction, .Neutral, .Inversion,
    .Conversion, MLTTTarget.LogicalRelation.Introductions.Pi,
    .Lambda.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Symmetry Transitivity Weakening Reduction Neutral
  Inversion Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Pi Lambda.

Section Eta.
  Context `{GenericTypingProperties}.

  (** Application under a weakening. *)
  Lemma RedTmEq_app_wk {l Γ Δ F G f f' a b} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ ||-<l> f ≅ f' : tProd F G] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
    [Δ ||-<l> tApp f⟨ρ⟩ a ≅ tApp f'⟨ρ⟩ b : G[a .: (ρ >> tRel)]].
  Proof.
    intros wfΔ hf hab; pose proof (RedTmEq_wk ρ wfΔ hf) as hfρ.
    rewrite <- wk_prod in hfρ.
    replace G[a .: (ρ >> tRel)] with G⟨wk_up F ρ⟩[a..] by (now bsimpl).
    exact (RedTmEq_app hfρ hab).
  Qed.

  Lemma redtm_app_wk {Γ Δ F G f nf a} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ |- f ⤳* nf : tProd F G] -> [Δ |- a : F⟨ρ⟩] ->
    [Δ |- tApp f⟨ρ⟩ a ⤳* tApp nf⟨ρ⟩ a : G[a .: (ρ >> tRel)]].
  Proof.
    intros wfΔ hr tya; pose proof (redtm_wk ρ wfΔ hr) as hrρ.
    rewrite <- wk_prod in hrρ.
    replace G[a .: (ρ >> tRel)] with G⟨wk_up F ρ⟩[a..] by (now bsimpl).
    exact (redtm_app hrρ tya).
  Qed.

  (** ** Function extensionality *)

  (** Reducible functions whose applications to reducibly equal
      arguments are reducibly equal, in every weakening, are reducibly
      equal. *)
  Theorem RedTmEq_funext {l Γ F G f g} :
    [Γ ||-<l> f : tProd F G] -> [Γ ||-<l> g : tProd F G] ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> tApp f⟨ρ⟩ a ≅ tApp g⟨ρ⟩ b : G[a .: (ρ >> tRel)]]) ->
    [Γ ||-<l> f ≅ g : tProd F G].
  Proof.
    intros hf hg hfg.
    pose proof hf as [R [h hRf]].
    assert (hΠ : [Γ ||-<l> tProd F G]) by (exists R; exact h).
    pose proof (LogRel_irrel_tm hg h) as hRg.
    exists R; split; [exact h|].
    destruct (LogRel_prod_inv h) as [ΠA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΠA) whnf_tProd) as eR.
    injection eR as eDR eCR.
    (* The relations of the parts are reducible equality. *)
    assert (hRA : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] -> RA Δ ρ a b ->
      [Δ ||-<l> a ≅ b : F⟨ρ⟩]).
    { intros Δ ρ a b wfΔ hab; pose proof (hdom Δ ρ wfΔ) as hd.
      rewrite <- eDR in hd; exists (RA Δ ρ); exact (conj hd hab). }
    assert (hRA' : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] ->
      [Δ ||-<l> a ≅ b : F⟨ρ⟩] -> RA Δ ρ a b).
    { intros Δ ρ a b wfΔ hab; pose proof (hdom Δ ρ wfΔ) as hd.
      rewrite <- eDR in hd; exact (LogRel_irrel_tm hab hd). }
    assert (hRB : forall Δ (ρ : Δ ≤ Γ) a b x y (wfΔ : [|- Δ]) (hab : RA Δ ρ a b),
      [Δ ||-<l> x ≅ y : G[a .: (ρ >> tRel)]] -> RB Δ ρ a b x y).
    { intros Δ ρ a b x y wfΔ hab hxy; pose proof (hcod Δ a b ρ wfΔ hab) as hc.
      rewrite <- eCR in hc; exact (LogRel_irrel_tm hxy hc). }
    assert (hRB' : forall Δ (ρ : Δ ≤ Γ) a b x y (wfΔ : [|- Δ]) (hab : RA Δ ρ a b),
      RB Δ ρ a b x y -> [Δ ||-<l> x ≅ y : G[a .: (ρ >> tRel)]]).
    { intros Δ ρ a b x y wfΔ hab hxy.
      pose proof (hRA' _ _ _ _ wfΔ (RedTmEq_refl_l (hRA _ _ _ _ wfΔ hab))) as haa.
      pose proof (hcod Δ a b ρ wfΔ hab) as hc; pose proof (hcod Δ a a ρ wfΔ haa) as hc'.
      rewrite <- eCR in hc, hc'.
      exists (RB Δ ρ a a); split; [exact hc'|].
      apply (LogRel_irrel hc hc'); exact hxy. }
    apply hE in hRf, hRg.
    destruct hRf as [nf nf' redf redf' funf funf' _ eqAppf].
    destruct hRg as [ng' ng redg' redg fung' fung _ eqAppg].
    unfold outTy in redf, redf', redg, redg'; rewrite eD, eC in redf, redf', redg, redg'.
    (* The applications of the normal forms. *)
    assert (happ : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> tApp nf⟨ρ⟩ a ≅ tApp ng⟨ρ⟩ b : G[a .: (ρ >> tRel)]]).
    { intros Δ a b ρ wfΔ hab.
      pose proof (RedTmEq_refl_l hab) as haa.
      pose proof (RedTmEq_refl_l (RedTmEq_sym hab)) as hbb.
      pose proof (hRA' _ _ _ _ wfΔ haa) as raa; pose proof (hRA' _ _ _ _ wfΔ hbb) as rbb.
      pose proof (hRB' _ _ _ _ _ _ wfΔ raa (eqAppf Δ a a ρ wfΔ raa)) as A1.
      pose proof (hRB' _ _ _ _ _ _ wfΔ rbb (eqAppg Δ b b ρ wfΔ rbb)) as B1.
      destruct (escape_RedTmEq haa) as [[tya _ _]].
      destruct (escape_RedTmEq hbb) as [[tyb _ _]].
      destruct (escape_RedTmEq A1) as [[_ tyA1 _]].
      destruct (escape_RedTmEq B1) as [[_ tyB1 _]].
      pose proof (RedTmEq_redSubst A1 (redtm_app_wk ρ wfΔ (tmr_wf_red redf) tya)
        (redtm_refl tyA1)) as A2.
      pose proof (RedTmEq_redSubst B1 (redtm_app_wk ρ wfΔ (tmr_wf_red redg') tyb)
        (redtm_refl tyB1)) as B2.
      refine (RedTmEq_trans (RedTmEq_trans A1 (RedTmEq_sym A2))
        (RedTmEq_trans (hfg _ _ _ ρ wfΔ hab) _)).
      exact (RedTmEq_conv (RedTyEq_cod_wk ρ wfΔ hΠ hab) B2). }
    (* At the last variable, for the conversion by η. *)
    pose proof (RedTyEq_prod_dom hΠ) as hF.
    destruct (escape_RedTyEq hF) as [[tyF _ _]].
    assert (wfΓF : [|- Γ ,, F]) by (apply wfc_cons; [eapply wfc_wft|]; exact tyF).
    pose proof (RedTyEq_wk (@wk1 Γ F) wfΓF hF) as hF1.
    destruct (escape_RedTyEq hF1) as [[_ _ c1]].
    assert (c : [Γ ,, F |- F⟨↑⟩ ≅ F⟨@wk1 Γ F⟩]) by (rewrite wk1_ren_on in *; exact c1).
    pose proof (RedTmEq_var0 hF1 c tyF) as hv.
    pose proof (happ _ _ _ (@wk1 Γ F) wfΓF hv) as hη.
    destruct (escape_RedTmEq hη) as [[_ _ cη]].
    destruct (escape_RedTyEq (RedTyEq_cod_wk (@wk1 Γ F) wfΓF hΠ hv)) as [[tyG _ _]].
    replace G[tRel 0 .: (@wk1 Γ F >> tRel)] with G in cη, tyG by (now bsimpl).
    rewrite 2!wk1_ren_on in cη.
    (* Reducible functions are well-typed ones. *)
    assert (hwf : forall k, isLRFun ΠA RA RB k -> inhabited (isWfFun Γ F G k)).
    { intros k [A' t tyA' cA' hbody|k' hk].
      - pose proof (hRA' _ _ _ _ wfΓF hv) as rv.
        pose proof (hRB' _ _ _ _ _ _ wfΓF rv (hbody _ _ _ (@wk1 Γ F) wfΓF rv)) as hb.
        replace t[tRel 0 .: (@wk1 Γ F >> tRel)] with t in hb by (now bsimpl).
        replace G[tRel 0 .: (@wk1 Γ F >> tRel)] with G in hb by (now bsimpl).
        destruct (escape_RedTmEq hb) as [[tyt _ _]].
        rewrite eD in cA'; constructor; exact (LamWfFun _ _ _ _ _ tyA' cA' tyt).
      - unfold outTy in hk; rewrite eD, eC in hk.
        constructor; exact (NeWfFun _ _ _ _ hk). }
    destruct (hwf _ funf) as [wff]; destruct (hwf _ fung) as [wfg].
    apply hE; exists nf ng.
    all: try (unfold outTy; rewrite eD, eC).
    - exact redf.
    - exact redg.
    - exact funf.
    - exact fung.
    - eapply convtm_eta; [exact tyF|exact tyG|exact (tmr_wf_r redf)|exact wff
        |exact (tmr_wf_r redg)|exact wfg|exact cη].
    - intros Δ a b ρ wfΔ hab; apply (hRB _ _ _ _ _ _ wfΔ hab).
      exact (happ _ _ _ ρ wfΔ (hRA _ _ _ _ wfΔ hab)).
  Qed.

  (** ** η *)

  Lemma eta_expand_subst_wk {Γ Δ} (ρ : Δ ≤ Γ) f a :
    (eta_expand f)[a .: (ρ >> tRel)] = tApp f⟨ρ⟩ a.
  Proof.
    cbn; f_equal; bsimpl; now rewrite rinstInst'_term.
  Qed.

  (** The η-expansion of a reducible function is reducibly equal to
      it. *)
  Theorem RedTmEq_eta {l Γ F G f} :
    [Γ ||-<l> f : tProd F G] -> [Γ ||-<l> tLambda F (eta_expand f) ≅ f : tProd F G].
  Proof.
    intros hf.
    assert (hΠ : [Γ ||-<l> tProd F G]) by (destruct hf as [R [h _]]; exists R; exact h).
    destruct (escape_RedTyEq (RedTyEq_prod_dom hΠ)) as [[tyF _ cF]].
    assert (hbody : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> (eta_expand f)[a .: (ρ >> tRel)] ≅ (eta_expand f)[b .: (ρ >> tRel)]
        : G[a .: (ρ >> tRel)]]).
    { intros Δ a b ρ wfΔ hab; rewrite 2!eta_expand_subst_wk.
      exact (RedTmEq_app_wk ρ wfΔ hf hab). }
    destruct (lam_body_wf hΠ hbody tyF cF) as [[_ [_ [tyt _]]]].
    pose proof (RedTmEq_lam hΠ tyF tyF cF cF hbody) as hlam.
    apply (RedTmEq_funext hlam hf).
    intros Δ a b ρ wfΔ hab.
    destruct (escape_RedTmEq hab) as [[tya _ _]].
    pose proof (RedTmEq_app_wk ρ wfΔ hf hab) as happ.
    destruct (escape_RedTmEq happ) as [[_ tyr _]].
    pose proof (redtm_beta_wk ρ wfΔ tyF tyt tya) as hβ.
    rewrite eta_expand_subst_wk in hβ.
    exact (RedTmEq_redSubst happ hβ (redtm_refl tyr)).
  Qed.

End Eta.
