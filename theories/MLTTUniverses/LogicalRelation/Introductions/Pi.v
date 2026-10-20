(** Reducible Π types of D3: the Π type of a reducible domain and
    codomain family, application of reducibly equal functions to
    reducibly equal arguments, and simple arrows.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/InstKripke.v,
    theories/LogicalRelation/Introductions/Poly.v, Pi.v, Application.v
    and SimpleArr.v at commit 9ca549d: instKripke and instKripkeFam,
    mkParamRedTy and LRPiPoly, codSubst and appcongTerm, ArrRedTy.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.TransitivityCases, .Escape,
    .Irrelevance, .Symmetry, .Transitivity, .Weakening, .Reduction,
    .Neutral, .Inversion.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import TransitivityCases
  Escape Irrelevance Symmetry Transitivity Weakening Reduction Neutral
  Inversion.

Section Pi.
  Context `{GenericTypingProperties}.

  (** ** Term relations as reducible equality *)

  (** The term relation of a derivation is reducible equality at its
      left type. *)
  Lemma LogRel_RedTmEq {l Γ A B R} :
    LogRel l Γ A B R -> RelEquiv R (fun t u => [Γ ||-<l> t ≅ u : A]).
  Proof.
    intros h t u; split.
    - intros hR; exists R; split; [|exact hR].
      exact (proj1 (LogRel_trans h (LogRel_sym h))).
    - intros [R' [h' hR']]; exact (proj1 (LogRel_irrel h' h t u) hR').
  Qed.

  Lemma RedTyEq_LogRel {l Γ A B} :
    [Γ ||-<l> A ≅ B] -> LogRel l Γ A B (fun t u => [Γ ||-<l> t ≅ u : A]).
  Proof. intros [R h]; exact (LR_rel_equiv h (LogRel_RedTmEq h)). Qed.

  Lemma RedTyEq_refl_l {l Γ A B} : [Γ ||-<l> A ≅ B] -> [Γ ||-<l> A].
  Proof. intros h; exact (RedTyEq_trans h (RedTyEq_sym h)). Qed.

  (** ** Kripke families at the identity and at the last variable *)

  Section Kripke.
    Context {l Γ F F' G G'} (wfΓ : [|- Γ])
      (hF : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> F⟨ρ⟩ ≅ F'⟨ρ⟩])
      (hG : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
        [Δ ||-<l> G[a .: (ρ >> tRel)] ≅ G'[b .: (ρ >> tRel)]]).

    Lemma instKripke : [Γ ||-<l> F ≅ F'].
    Proof. pose proof (hF Γ wk_id wfΓ) as h; rewrite 2!wk_id_ren_on in h; exact h. Qed.

    (** The codomains are related over any type convertible to the
        domain. *)
    Lemma instKripkeFam_at {F''} :
      [Γ |- F''] -> [Γ |- F'' ≅ F] -> [Γ ,, F'' ||-<l> G ≅ G'].
    Proof.
      intros tyF'' cF''.
      assert (wfΓF : [|- Γ ,, F'']) by (apply wfc_cons; assumption).
      pose proof (RedTyEq_refl_l (hF _ (@wk1 Γ F'') wfΓF)) as hF1.
      assert (c : [Γ ,, F'' |- F''⟨↑⟩ ≅ F⟨@wk1 Γ F''⟩]).
      { pose proof (convty_wk (@wk1 Γ F'') wfΓF cF'') as c.
        rewrite !wk1_ren_on in c; rewrite !wk1_ren_on; exact c. }
      pose proof (hG _ _ _ (@wk1 Γ F'') wfΓF (RedTmEq_var0 hF1 c tyF''))
        as hinst.
      rewrite 2!var0_wk1_id in hinst; exact hinst.
    Qed.

    Lemma instKripkeFam : [Γ ,, F ||-<l> G ≅ G'].
    Proof.
      destruct (escape_RedTyEq instKripke) as [[tyF _ cF]].
      apply instKripkeFam_at; [exact tyF|eapply lrefl; exact cF].
    Qed.

  End Kripke.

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
