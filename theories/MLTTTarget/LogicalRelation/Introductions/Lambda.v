(** Abstractions in D5's logical relation: abstractions over types
    convertible to the domain of a reducible Π type, whose bodies map
    reducibly equal arguments to reducibly equal results, are reducibly
    equal at the Π type. The codomain under a weakening and the
    bodies related to themselves are instances of LibLogRel's
    LogRelIntroPiProp.v; β-reduction under a weakening, the bodies'
    typing over a type convertible to the domain, and the applications
    and η-expansions of two such abstractions are instances of its
    LogRelIntroLambdaProp.v. Then function extensionality: reducible
    functions whose applications to reducibly equal arguments are
    reducibly equal, in every weakening, are reducibly equal, so the
    η-expansion of a reducible function is reducibly equal to it.
    Application under a weakening and η are instances of LibLogRel's
    LogRelIntroEtaProp.v, and extensionality of its
    LogRelIntroFunextProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (lamPiRedTm, lamPiRedTm', lamCongValid; then isLRFun_isWfFun,
    redtm_app_helper, ηeqEqTerm, etaValid), stated here for the
    relation rather than for validity: the bodies are given under every
    weakening and the applications at every pair of reducibly equal
    arguments, and the conversion of the abstractions comes from η and
    the applications rather than from lambda_cong.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Lambda,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Reduction Neutral Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import Pi.
From Loquat.LibLogRel Require LogRelIntroPiProp LogRelIntroLambdaProp
  LogRelIntroParamPartsProp.
From Loquat.LibLogRel Require LogRelIntroEtaProp LogRelIntroFunextProp.

Section Lambda.
  Context `{GenericTypingProperties}.

  (** The codomain at a weakening. *)
  Lemma RedTyEq_cod_wk {l Γ Δ F G a b} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ ||-<l> tProd F G] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
    [Δ ||-<l> G[a .: (ρ >> tRel)] ≅ G[b .: (ρ >> tRel)]].
  Proof.
    exact (LogRelIntroPiProp.RedTyEq_cod_wk_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ _ _ _ h hu => RedTyEq_cod_subst h hu) ρ).
  Qed.

  Section Body.
    Context {l Γ F G t u} (hΠ : [Γ ||-<l> tProd F G])
      (htu : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
        [Δ ||-<l> t[a .: (ρ >> tRel)] ≅ u[b .: (ρ >> tRel)]
          : G[a .: (ρ >> tRel)]]).

    (** Each body is related to itself. *)
    Lemma lam_body_l {Δ a b} (ρ : Δ ≤ Γ) :
      [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> t[a .: (ρ >> tRel)] ≅ t[b .: (ρ >> tRel)] : G[a .: (ρ >> tRel)]].
    Proof.
      exact (LogRelIntroPiProp.lam_body_l_prop RedTyEq RedTmEq
        (fun _ _ _ _ _ _ _ _ h hu => RedTyEq_cod_subst h hu) hΠ htu ρ).
    Qed.

    Lemma lam_body_r {Δ a b} (ρ : Δ ≤ Γ) :
      [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> u[a .: (ρ >> tRel)] ≅ u[b .: (ρ >> tRel)] : G[a .: (ρ >> tRel)]].
    Proof.
      exact (LogRelIntroPiProp.lam_body_r_prop RedTyEq RedTmEq
        htu ρ).
    Qed.

    (** The bodies are well-typed and convertible over any type
        convertible to the domain. *)
    Lemma lam_body_wf {A} : [Γ |- A] -> [Γ |- F ≅ A] ->
      inhabited ([Γ ,, A |- G] × [Γ ,, A |- G ≅ G] × [Γ ,, A |- t : G]
        × [Γ ,, A |- u : G] × [Γ ,, A |- t ≅ u : G]).
    Proof.
      exact (LogRelIntroLambdaProp.lam_body_wf_prop
        (fun _ _ _ _ ρ w c => convty_wk ρ w c) (fun _ _ _ c => CRelationClasses.symmetry c)
        RedTyEq RedTmEq
        (fun _ _ _ _ _ h => let 'ex_intro _ R (conj h' _) := h in ex_intro _ R h')
        (fun _ _ _ _ h => RedTyEq_prod_dom h)
        hΠ htu).
    Qed.

  End Body.

  (** β-reduction under a weakening. *)
  Lemma redtm_beta_wk {Γ Δ A t G a} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ |- A] -> [Γ ,, A |- t : G] -> [Δ |- a : A⟨ρ⟩] ->
    [Δ |- tApp (tLambda A t)⟨ρ⟩ a ⤳* t[a .: (ρ >> tRel)] : G[a .: (ρ >> tRel)]].
  Proof.
    exact (LogRelIntroLambdaProp.redtm_beta_wk_prop (fun _ _ _ ρ w h => wft_wk ρ w h)
      (fun _ _ _ _ ρ w h => ty_wk ρ w h) (fun _ _ _ _ _ tA tt tu => redtm_beta tA tt tu) ρ).
  Qed.

  (** ** Abstractions *)

  (** Abstractions over types convertible to the domain, whose bodies
      map reducibly equal arguments to reducibly equal results, are
      reducibly equal. *)
  Theorem RedTmEq_lam {l Γ F G A A' t u} :
    [Γ ||-<l> tProd F G] -> [Γ |- A] -> [Γ |- A'] ->
    [Γ |- F ≅ A] -> [Γ |- F ≅ A'] ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> t[a .: (ρ >> tRel)] ≅ u[b .: (ρ >> tRel)]
        : G[a .: (ρ >> tRel)]]) ->
    [Γ ||-<l> tLambda A t ≅ tLambda A' u : tProd F G].
  Proof.
    intros hΠ tyA tyA' cFA cFA' htu.
    pose proof (RedTyEq_prod_dom hΠ) as hF.
    destruct (escape_RedTyEq hF) as [[tyF _ cF]].
    destruct (lam_body_wf hΠ htu tyF cF) as [[tyGF [cGF [tytF [tyuF _]]]]].
    destruct (lam_body_wf hΠ htu tyA cFA) as [[_ [cGA [tytA _]]]].
    destruct (lam_body_wf hΠ htu tyA' cFA') as [[_ [cGA' [_ [tyuA' _]]]]].
    assert (tyL : [Γ |- tLambda A t : tProd F G]).
    { eapply ty_conv; [exact (ty_lam tyA tytA)|].
      apply convty_prod; [exact tyA|symmetry; exact cFA|exact cGA]. }
    assert (tyR : [Γ |- tLambda A' u : tProd F G]).
    { eapply ty_conv; [exact (ty_lam tyA' tyuA')|].
      apply convty_prod; [exact tyA'|symmetry; exact cFA'|exact cGA']. }
    pose proof (LogRelIntroLambdaProp.lam_app_eta_prop
      (fun _ _ _ ρ w h => wft_wk ρ w h) (fun _ _ _ _ ρ w h => ty_wk ρ w h)
      (fun _ _ _ _ h c => ty_conv h c) (fun _ _ _ _ ρ w c => convty_wk ρ w c)
      (fun _ _ _ c => CRelationClasses.symmetry c)
      (fun _ _ _ _ _ tA tt tu => redtm_beta tA tt tu) (fun _ _ _ _ _ r c => redtm_conv r c)
      RedTyEq RedTmEq
      (fun _ _ _ _ _ h => let 'ex_intro _ R (conj h' _) := h in ex_intro _ R h')
      (fun _ _ _ _ h => RedTyEq_prod_dom h)
      (fun _ _ _ _ _ _ _ _ h hu => RedTyEq_cod_subst h hu)
      hΠ htu tyA tyA' cFA cFA') as [happ [ceta]].
    pose proof hΠ as [R h]; exists R; split; [exact h|].
    destruct (LogRel_prod_inv h) as [ΠA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΠA) whnf_tProd) as eR.
    injection eR as eDR eCR.
    (* The relations of the parts are reducible equality. *)
    rewrite <- eDR in hdom; rewrite <- eCR in hcod.
    pose proof (LogRelIntroParamPartsProp.param_dom_tm LogRel hdom) as hRA.
    pose proof (LogRelIntroParamPartsProp.param_tm_cod LogRel hcod
      (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')) as hRB.
    apply hE.
    exists (tLambda A t) (tLambda A' u).
    all: try (unfold outTy; rewrite eD, eC).
    - apply redtmwf_refl, tyL.
    - apply redtmwf_refl, tyR.
    - apply LamLRFun; [exact tyA|rewrite eD; exact cFA|].
      intros Δ a b ρ wfΔ hab; apply (hRB _ _ _ _ _ _ wfΔ hab).
      exact (lam_body_l hΠ htu ρ wfΔ (hRA _ _ _ _ wfΔ hab)).
    - apply LamLRFun; [exact tyA'|rewrite eD; exact cFA'|].
      intros Δ a b ρ wfΔ hab; apply (hRB _ _ _ _ _ _ wfΔ hab).
      exact (lam_body_r htu ρ wfΔ (hRA _ _ _ _ wfΔ hab)).
    - eapply convtm_eta; [exact tyF|exact tyGF|exact tyL| |exact tyR| |exact ceta].
      + exact (LamWfFun _ _ _ _ _ tyA cFA tytF).
      + exact (LamWfFun _ _ _ _ _ tyA' cFA' tyuF).
    - intros Δ a b ρ wfΔ hab; apply (hRB _ _ _ _ _ _ wfΔ hab).
      exact (happ _ _ _ ρ wfΔ (hRA _ _ _ _ wfΔ hab)).
  Qed.

End Lambda.

Section Eta.
  Context `{GenericTypingProperties}.

  (** Reduction of an application under a weakening. *)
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
    exact (LogRelIntroFunextProp.RedTmEq_funext_prop LogRel
      (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')
 (fun _ _ _ h => redtm_refl h)
      (fun _ _ _ _ _ _ h => LogRel_prod_inv h) (fun _ _ _ _ _ r => prod_red_inj r)
      (fun _ _ _ _ _ _ h => RedTyEq_prod_dom h)
      (fun _ _ _ _ _ _ _ ρ w h h' => RedTyEq_cod_wk ρ w h h')
      (fun _ _ _ _ _ _ _ ρ w r t => redtm_app_wk ρ w r t)
      (fun _ _ _ _ _ tA tB tf wf tg wg c => convtm_eta tA tB tf wf tg wg c)).
  Qed.

  (** ** η *)

  (** The η-expansion of a reducible function is reducibly equal to
      it. *)
  Theorem RedTmEq_eta {l Γ F G f} :
    [Γ ||-<l> f : tProd F G] -> [Γ ||-<l> tLambda F (eta_expand f) ≅ f : tProd F G].
  Proof.
    exact (LogRelIntroEtaProp.RedTmEq_eta_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ _ _ _ h h' => RedTmEq_app h h')
      (fun _ _ _ _ _ h => let 'ex_intro _ R (conj h' _) := h in ex_intro _ R h')
      (fun _ _ _ _ h => RedTyEq_prod_dom h)
      (fun _ _ _ _ _ _ hΠ htu _ tyA cA =>
        let 'inhabits (_, (_, (tyt, _))) := lam_body_wf hΠ htu tyA cA in
        inhabits tyt)
      (fun _ _ _ _ _ _ _ _ hΠ tA tA' c c' htu => RedTmEq_lam hΠ tA tA' c c' htu)
      (fun _ _ _ _ _ _ hf hg h => RedTmEq_funext hf hg h)
      (fun _ _ _ _ _ _ ρ w tA tt ta => redtm_beta_wk ρ w tA tt ta)
      (fun _ _ _ h => redtm_refl h)).
  Qed.

End Eta.
