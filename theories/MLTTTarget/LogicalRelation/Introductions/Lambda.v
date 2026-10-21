(** Abstractions in D5's logical relation: abstractions over types
    convertible to the domain of a reducible Π type, whose bodies map
    reducibly equal arguments to reducibly equal results, are reducibly
    equal at the Π type.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (lamPiRedTm, lamPiRedTm', lamCongValid), stated here for the
    relation rather than for validity: the bodies are given under every
    weakening and at every pair of reducibly equal arguments, and the
    conversion of the abstractions comes from η and the applications
    rather than from lambda_cong.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Lambda,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Irrelevance, .Symmetry,
    .Transitivity, .Weakening, .Reduction, .Neutral, .Inversion,
    .Conversion, MLTTTarget.LogicalRelation.Introductions.Pi.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Symmetry Transitivity Weakening Reduction Neutral
  Inversion Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import Pi.

Section Lambda.
  Context `{GenericTypingProperties}.

  (** The codomain at a weakening. *)
  Lemma RedTyEq_cod_wk {l Γ Δ F G a b} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ ||-<l> tProd F G] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
    [Δ ||-<l> G[a .: (ρ >> tRel)] ≅ G[b .: (ρ >> tRel)]].
  Proof.
    intros wfΔ hΠ hab.
    pose proof (RedTyEq_wk ρ wfΔ hΠ) as hΠρ.
    rewrite <- wk_prod in hΠρ.
    pose proof (RedTyEq_cod_subst hΠρ hab) as h.
    replace G[a .: (ρ >> tRel)] with G⟨wk_up F ρ⟩[a..] by (now bsimpl).
    replace G[b .: (ρ >> tRel)] with G⟨wk_up F ρ⟩[b..] by (now bsimpl).
    exact h.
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
      intros wfΔ hab.
      pose proof (htu _ _ _ ρ wfΔ (RedTmEq_refl_l (RedTmEq_sym hab))) as hbb.
      exact (RedTmEq_trans (htu _ _ _ ρ wfΔ hab)
        (RedTmEq_conv (RedTyEq_cod_wk ρ wfΔ hΠ hab) (RedTmEq_sym hbb))).
    Qed.

    Lemma lam_body_r {Δ a b} (ρ : Δ ≤ Γ) :
      [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> u[a .: (ρ >> tRel)] ≅ u[b .: (ρ >> tRel)] : G[a .: (ρ >> tRel)]].
    Proof.
      intros wfΔ hab.
      pose proof (htu _ _ _ ρ wfΔ (RedTmEq_refl_l hab)) as haa.
      exact (RedTmEq_trans (RedTmEq_sym haa) (htu _ _ _ ρ wfΔ hab)).
    Qed.

    (** The bodies are well-typed and convertible over any type
        convertible to the domain. *)
    Lemma lam_body_wf {A} : [Γ |- A] -> [Γ |- F ≅ A] ->
      inhabited ([Γ ,, A |- G] × [Γ ,, A |- G ≅ G] × [Γ ,, A |- t : G]
        × [Γ ,, A |- u : G] × [Γ ,, A |- t ≅ u : G]).
    Proof.
      intros tyA cFA.
      assert (wfΓA : [|- Γ ,, A]) by (apply wfc_cons; [eapply wfc_wft|]; exact tyA).
      pose proof (RedTyEq_wk (@wk1 Γ A) wfΓA (RedTyEq_prod_dom hΠ)) as hF1.
      assert (c : [Γ ,, A |- A⟨↑⟩ ≅ F⟨@wk1 Γ A⟩]).
      { pose proof (convty_wk (@wk1 Γ A) wfΓA cFA) as c.
        symmetry in c;
        rewrite wk1_ren_on in c; exact c. }
      pose proof (htu _ _ _ (@wk1 Γ A) wfΓA (RedTmEq_var0 hF1 c tyA)) as h.
      replace t[tRel 0 .: (@wk1 Γ A >> tRel)] with t in h by (now bsimpl).
      replace u[tRel 0 .: (@wk1 Γ A >> tRel)] with u in h by (now bsimpl).
      replace G[tRel 0 .: (@wk1 Γ A >> tRel)] with G in h by (now bsimpl).
      destruct (escape_RedTmEq h) as [[tyt tyu ctu]].
      destruct h as [R [hR _]]; destruct (escape hR) as [[tyG _ cG]].
      constructor; exact (tyG, cG, tyt, tyu, ctu).
    Qed.

  End Body.

  (** β-reduction under a weakening. *)
  Lemma redtm_beta_wk {Γ Δ A t G a} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ |- A] -> [Γ ,, A |- t : G] -> [Δ |- a : A⟨ρ⟩] ->
    [Δ |- tApp (tLambda A t)⟨ρ⟩ a ⤳* t[a .: (ρ >> tRel)] : G[a .: (ρ >> tRel)]].
  Proof.
    intros wfΔ tyA tyt tya.
    pose proof (wft_wk ρ wfΔ tyA) as tyAρ.
    assert (wfΔA : [|- Δ ,, A⟨ρ⟩]) by (apply wfc_cons; assumption).
    pose proof (ty_wk (wk_up A ρ) wfΔA tyt) as tytρ.
    rewrite <- wk_lam.
    replace t[a .: (ρ >> tRel)] with t⟨wk_up A ρ⟩[a..] by (now bsimpl).
    replace G[a .: (ρ >> tRel)] with G⟨wk_up A ρ⟩[a..] by (now bsimpl).
    exact (redtm_beta tyAρ tytρ tya).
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
    assert (happ : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> tApp (tLambda A t)⟨ρ⟩ a ≅ tApp (tLambda A' u)⟨ρ⟩ b
        : G[a .: (ρ >> tRel)]]).
    { intros Δ a b ρ wfΔ hab.
      destruct (escape_RedTmEq hab) as [[tya tyb _]].
      destruct (escape_RedTyEq (RedTyEq_cod_wk ρ wfΔ hΠ hab)) as [[_ _ cG]].
      eapply RedTmEq_redSubst; [exact (htu _ _ _ ρ wfΔ hab)| |].
      - exact (redtm_beta_wk ρ wfΔ tyA tytA (ty_conv tya (convty_wk ρ wfΔ cFA))).
      - eapply redtm_conv; [|symmetry; exact cG].
        exact (redtm_beta_wk ρ wfΔ tyA' tyuA' (ty_conv tyb (convty_wk ρ wfΔ cFA'))). }
    assert (ceta : inhabited
      ([Γ ,, F |- eta_expand (tLambda A t) ≅ eta_expand (tLambda A' u) : G])).
    { assert (wfΓF : [|- Γ ,, F]) by (apply wfc_cons; [eapply wfc_wft|]; exact tyF).
      pose proof (RedTyEq_wk (@wk1 Γ F) wfΓF hF) as hF1.
      destruct (escape_RedTyEq hF1) as [[_ _ c1]].
      assert (c : [Γ ,, F |- F⟨↑⟩ ≅ F⟨@wk1 Γ F⟩]) by (rewrite wk1_ren_on in *; exact c1).
      pose proof (happ _ _ _ (@wk1 Γ F) wfΓF (RedTmEq_var0 hF1 c tyF)) as h.
      destruct (escape_RedTmEq h) as [[_ _ ch]].
      replace G[tRel 0 .: (@wk1 Γ F >> tRel)] with G in ch by (now bsimpl).
      rewrite 2!wk1_ren_on in ch; constructor; exact ch. }
    destruct ceta as [ceta].
    pose proof hΠ as [R h]; exists R; split; [exact h|].
    destruct (LogRel_prod_inv h) as [ΠA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΠA) whnf_tProd) as eR.
    injection eR as eDR eCR.
    assert (hRA : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] -> RA Δ ρ a b ->
      [Δ ||-<l> a ≅ b : F⟨ρ⟩]).
    { intros Δ ρ a b wfΔ hab; pose proof (hdom Δ ρ wfΔ) as hd.
      rewrite <- eDR in hd; exists (RA Δ ρ); exact (conj hd hab). }
    assert (hRB : forall Δ (ρ : Δ ≤ Γ) a b x y (wfΔ : [|- Δ]) (hab : RA Δ ρ a b),
      [Δ ||-<l> x ≅ y : G[a .: (ρ >> tRel)]] -> RB Δ ρ a b x y).
    { intros Δ ρ a b x y wfΔ hab hxy; pose proof (hcod Δ a b ρ wfΔ hab) as hc.
      rewrite <- eCR in hc; exact (LogRel_irrel_tm hxy hc). }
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
