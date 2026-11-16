(** Function extensionality in D5's logical relation: reducible
    functions whose applications to reducibly equal arguments are
    reducibly equal, in every weakening, are reducibly equal, so the
    η-expansion of a reducible function is reducibly equal to it.
    Application under a weakening and η are instances of LibLogRel's
    LogRelIntroEtaProp.v, and extensionality of its
    LogRelIntroFunextProp.v.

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
From Loquat.LibLogRel Require LogRelIntroEtaProp LogRelIntroFunextProp.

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
      (fun _ _ _ _ h => escape_RedTyEq h) (fun _ _ _ _ _ h => escape_RedTmEq h)
      (fun _ _ _ _ _ h => RedTmEq_refl_l h) (fun _ _ _ _ _ h => RedTmEq_sym h)
      (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h') (fun _ _ _ _ _ _ h h' => RedTmEq_conv h h')
      (fun _ _ _ _ _ _ _ h r r' => RedTmEq_redSubst h r r')
      (fun _ _ _ _ _ ρ w h => RedTyEq_wk ρ w h)
      (fun _ _ _ _ h c t => RedTmEq_var0 h c t) (fun _ _ _ h => redtm_refl h)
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
