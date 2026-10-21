(** Reducible Σ types of D5: the Σ type of a reducible domain and
    codomain family, and the projections of reducibly equal pairs.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Poly.v and Sigma.v at commit
    9ca549d: mkParamRedTy for Σ, fstRed and sndRed.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Sigma,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.TransitivityCases, .Escape,
    .Irrelevance, .Symmetry, .Transitivity, .Reduction, .Inversion, .Conversion,
    .InstKripke.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import TransitivityCases
  Escape Irrelevance Symmetry Transitivity Reduction Inversion Conversion
  InstKripke.

Section Sigma.
  Context `{GenericTypingProperties}.

  (** ** Σ types *)

  Theorem RedTyEq_sig {l Γ F F' G G'} :
    [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> F⟨ρ⟩ ≅ F'⟨ρ⟩]) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> G[a .: (ρ >> tRel)] ≅ G'[b .: (ρ >> tRel)]]) ->
    [Γ ||-<l> tSig F G ≅ tSig F' G'].
  Proof.
    intros wfΓ hF hG.
    destruct (escape_RedTyEq (instKripke wfΓ hF)) as [[tyF tyF' cF]].
    destruct (escape_RedTyEq (instKripkeFam wfΓ hF hG)) as [[tyG _ cG]].
    destruct (escape_RedTyEq (instKripkeFam_at wfΓ hF hG tyF'
      ltac:(symmetry; exact cF))) as [[_ tyG' _]].
    pose (ΣA := Build_ParamRedTy tSig Γ (tSig F G) (tSig F' G') F F' G G'
      (redtywf_refl (wft_sig tyF tyG)) (redtywf_refl (wft_sig tyF' tyG'))
      tyF tyG tyF' tyG' cF (convty_sig tyF cF cG)).
    exists (SigRedTmEq ΣA (fun Δ ρ a b => [Δ ||-<l> a ≅ b : F⟨ρ⟩])
      (fun Δ ρ a b t u => [Δ ||-<l> t ≅ u : G[a .: (ρ >> tRel)]])).
    eapply LRSig; [| |apply RelEquiv_refl].
    - intros Δ ρ wfΔ; exact (RedTyEq_LogRel (hF Δ ρ wfΔ)).
    - intros Δ a b ρ wfΔ hab; exact (RedTyEq_LogRel (hG Δ a b ρ wfΔ hab)).
  Qed.

  (** ** Domain and codomain *)

  Theorem RedTyEq_sig_dom {l Γ F F' G G'} :
    [Γ ||-<l> tSig F G ≅ tSig F' G'] -> [Γ ||-<l> F ≅ F'].
  Proof.
    intros [R h].
    destruct (LogRel_sig_inv h) as [ΣA [RA [RB [_ [_ [hdom _]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΣA) whnf_tSig) as eR.
    injection eR as eDR eCR.
    pose proof (hdom Γ wk_id (wfc_wft (domTyL _ _ _ _ ΣA))) as hF.
    rewrite <- eDR, !wk_id_ren_on in hF; exists (RA Γ wk_id); exact hF.
  Qed.

  Theorem RedTyEq_sig_cod {l Γ F F' G G' u u'} :
    [Γ ||-<l> tSig F G ≅ tSig F' G'] -> [Γ ||-<l> u ≅ u' : F] ->
    [Γ ||-<l> G[u..] ≅ G'[u'..]].
  Proof.
    intros [R h] huu'.
    destruct (LogRel_sig_inv h) as [ΣA [RA [RB [_ [_ [hdom [hcod _]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΣA) whnf_tSig) as eR.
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

  (** ** Projections *)

  (** The parts of a derivation at a Σ type relating it to itself, at
      the identity weakening, with the projections of reducibly equal
      pairs. *)
  Lemma sig_parts {l Γ F G p p'} :
    [Γ ||-<l> p ≅ p' : tSig F G] ->
    exists (RA : term -> term -> Prop) (RB : term -> term -> term -> term -> Prop)
      (nfL nfR : term),
      LogRel l Γ F F RA /\
      (forall a b, RA a b -> LogRel l Γ G[a..] G[b..] (RB a b)) /\
      inhabited ([Γ |- p :⤳*: nfL : tSig F G]) /\
      inhabited ([Γ |- p' :⤳*: nfR : tSig F G]) /\
      RA (tFst nfL) (tFst nfR) /\ RB (tFst nfL) (tFst nfR) (tSnd nfL) (tSnd nfR).
  Proof.
    intros [R [h hpp']].
    destruct (LogRel_sig_inv h) as [ΣA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΣA) whnf_tSig) as eR.
    injection eR as eDR eCR.
    apply hE in hpp'; destruct hpp' as [nfL nfR redt redt' _ _ _ eqFst eqSnd].
    pose proof (wfc_redtm (tmr_wf_red redt)) as wfΓ.
    exists (RA Γ wk_id), (RB Γ wk_id), nfL, nfR.
    pose proof (hdom Γ wk_id wfΓ) as hF.
    rewrite <- eDR, !wk_id_ren_on in hF.
    unfold outTy in redt, redt'; rewrite eD, eC in redt, redt'.
    pose proof (eqFst Γ wk_id wfΓ) as hfst; pose proof (eqSnd Γ wk_id wfΓ) as hsnd.
    rewrite !wk_id_ren_on in hfst, hsnd.
    split; [exact hF|]; split; [|split; [constructor; exact redt|split;
      [constructor; exact redt'|split; assumption]]].
    intros a b hab; pose proof (hcod Γ a b wk_id wfΓ hab) as hc.
    rewrite <- eCR in hc.
    replace (G[a .: (wk_id (Γ := Γ)) >> tRel]) with G[a..] in hc by (now bsimpl).
    replace (G[b .: (wk_id (Γ := Γ)) >> tRel]) with G[b..] in hc by (now bsimpl).
    exact hc.
  Qed.

  Theorem RedTmEq_fst {l Γ F G p p'} :
    [Γ ||-<l> p ≅ p' : tSig F G] -> [Γ ||-<l> tFst p ≅ tFst p' : F].
  Proof.
    intros hp; destruct (sig_parts hp)
      as [RA [RB [nfL [nfR [hF [_ [[redt] [[redt'] [hfst _]]]]]]]]].
    exists RA; split; [exact hF|].
    exact (LogRel_redSubstTmEq hF hfst (redtm_fst (tmr_wf_red redt))
      (redtm_fst (tmr_wf_red redt'))).
  Qed.

  Theorem RedTmEq_snd {l Γ F G p p'} :
    [Γ ||-<l> p ≅ p' : tSig F G] ->
    [Γ ||-<l> tSnd p ≅ tSnd p' : G[(tFst p)..]].
  Proof.
    intros hp; destruct (sig_parts hp)
      as [RA [RB [nfL [nfR [hF [hG [[redt] [[redt'] [hfst hsnd]]]]]]]]].
    pose proof (redtm_fst (tmr_wf_red redt)) as rf.
    pose proof (redtm_fst (tmr_wf_red redt')) as rf'.
    (* The first projections of [p], [p'] and the normal form of [p]
       are related. *)
    pose proof (LogRel_redSubstTm hF
      (LogRel_tm_trans hF hfst (LogRel_tm_sym hF hfst)) rf) as h1.
    pose proof (LogRel_redSubstTmEq hF hfst rf rf') as h2.
    pose proof (hG _ _ hfst) as hc.
    assert (hnf : [Γ ||-<l> tSnd nfL ≅ tSnd nfR : G[(tFst nfL)..]]).
    { eexists; split; [exact (proj1 (LogRel_trans hc (LogRel_sym hc)))|].
      exact hsnd. }
    destruct (escape (hG _ _ h2)) as [[_ _ c2]].
    eapply RedTmEq_redSubst.
    - eapply RedTmEq_conv; [eexists; exact (hG _ _ h1)|exact hnf].
    - exact (redtm_snd (tmr_wf_red redt)).
    - eapply redtm_conv; [exact (redtm_snd (tmr_wf_red redt'))|].
      symmetry; exact c2.
  Qed.

End Sigma.
