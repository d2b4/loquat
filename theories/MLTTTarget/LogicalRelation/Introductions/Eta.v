(** Function extensionality in D5's logical relation: reducible
    functions whose applications to reducibly equal arguments are
    reducibly equal, in every weakening, are reducibly equal, so the
    η-expansion of a reducible function is reducibly equal to it.
    Application under a weakening and η are instances of LibLogRel's
    LogRelIntroEtaProp.v.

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

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Symmetry Transitivity Weakening Reduction Neutral
  Inversion Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Pi Lambda.
From Loquat.LibLogRel Require LogRelIntroEtaProp.

Section Eta.
  Context `{GenericTypingProperties}.

  (** Application under a weakening. *)
  Lemma RedTmEq_app_wk {l Γ Δ F G f f' a b} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ ||-<l> f ≅ f' : tProd F G] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
    [Δ ||-<l> tApp f⟨ρ⟩ a ≅ tApp f'⟨ρ⟩ b : G[a .: (ρ >> tRel)]].
  Proof.
    exact (LogRelIntroEtaProp.RedTmEq_app_wk_prop RedTmEq
      (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h)
      (fun _ _ _ _ _ _ _ _ h h' => RedTmEq_app h h') ρ).
  Qed.

  Lemma redtm_app_wk {Γ Δ F G f nf a} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ |- f ⤳* nf : tProd F G] -> [Δ |- a : F⟨ρ⟩] ->
    [Δ |- tApp f⟨ρ⟩ a ⤳* tApp nf⟨ρ⟩ a : G[a .: (ρ >> tRel)]].
  Proof.
    exact (LogRelIntroEtaProp.redtm_app_wk_prop
      (fun _ _ _ _ _ ρ w h => redtm_wk ρ w h)
      (fun _ _ _ _ _ _ h h' => redtm_app h h') ρ).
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
  Proof. exact (LogRelIntroEtaProp.eta_expand_subst_wk_prop ρ f a). Qed.

  (** The η-expansion of a reducible function is reducibly equal to
      it. *)
  Theorem RedTmEq_eta {l Γ F G f} :
    [Γ ||-<l> f : tProd F G] -> [Γ ||-<l> tLambda F (eta_expand f) ≅ f : tProd F G].
  Proof.
    exact (LogRelIntroEtaProp.RedTmEq_eta_prop RedTyEq RedTmEq
      (fun _ _ _ _ h => escape_RedTyEq h) (fun _ _ _ _ _ h => escape_RedTmEq h)
      (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h)
      (fun _ _ _ _ _ _ _ _ h h' => RedTmEq_app h h')
      (fun _ _ _ _ _ h => let 'ex_intro _ R (conj h' _) := h in ex_intro _ R h')
      (fun _ _ _ _ h => RedTyEq_prod_dom h)
      (fun _ _ _ _ _ _ hΠ htu _ tyA cA =>
        let 'inhabits (_, (_, (tyt, _))) := lam_body_wf hΠ htu tyA cA in
        inhabits tyt)
      (fun _ _ _ _ _ _ _ _ hΠ tA tA' c c' htu => RedTmEq_lam hΠ tA tA' c c' htu)
      (fun _ _ _ _ _ _ hf hg h => RedTmEq_funext hf hg h)
      (fun _ _ _ _ _ _ ρ w tA tt ta => redtm_beta_wk ρ w tA tt ta)
      (fun _ _ _ _ _ _ _ h r r' => RedTmEq_redSubst h r r')
      (fun _ _ _ h => redtm_refl h)).
  Qed.

End Eta.
