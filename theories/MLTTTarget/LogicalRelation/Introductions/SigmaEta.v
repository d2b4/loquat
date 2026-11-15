(** Extensionality of pairs in D5's logical relation: reducible terms of
    a Σ type whose projections are reducibly equal are reducibly equal,
    so the η-expansion of a reducible pair is reducibly equal to it. The
    projections of terms reducibly equal to related ones and the
    η-expansion are instances of LibLogRel's LogRelIntroSigmaEtaProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d
    (sigEtaRed), with the projections given at the identity weakening
    and transported to every weakening through the normal forms, and
    theories/Validity/Introductions/Sigma.v (sigEtaValid), stated here
    for the relation.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.SigmaEta,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Symmetry Transitivity Weakening Reduction
  Inversion Conversion.
From Loquat.LibLogRel Require Import LogRelTransitivityParamProp.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Sigma SigmaPair.
From Loquat.LibLogRel Require LogRelIntroSigmaEtaProp.

Section SigmaEta.
  Context `{GenericTypingProperties}.

  (** Projections of terms reducibly equal to related ones are related. *)
  Lemma sig_ext_parts {l Γ F G p q np nq} :
    [Γ ||-<l> tSig F G] ->
    [Γ ||-<l> p ≅ np : tSig F G] -> [Γ ||-<l> q ≅ nq : tSig F G] ->
    [Γ ||-<l> tFst p ≅ tFst q : F] ->
    [Γ ||-<l> tSnd p ≅ tSnd q : G[(tFst p)..]] ->
    [Γ ||-<l> tFst np ≅ tFst nq : F] /\
    [Γ ||-<l> tSnd np ≅ tSnd nq : G[(tFst np)..]].
  Proof.
    exact (LogRelIntroSigmaEtaProp.sig_ext_parts_prop (Sig := tSig) (Fst := tFst) (Snd := tSnd)
      RedTyEq RedTmEq
      (fun _ _ _ _ _ h => RedTmEq_sym h) (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h')
      (fun _ _ _ _ _ _ h h' => RedTmEq_conv h h')
      (fun _ _ _ _ _ _ _ _ h h' => RedTyEq_sig_cod h h')
      (fun _ _ _ _ _ _ h => RedTmEq_fst h) (fun _ _ _ _ _ _ h => RedTmEq_snd h)).
  Qed.

  (** ** Extensionality of pairs *)

  Theorem RedTmEq_sig_ext {l Γ F G p q} :
    [Γ ||-<l> p : tSig F G] -> [Γ ||-<l> q : tSig F G] ->
    [Γ ||-<l> tFst p ≅ tFst q : F] ->
    [Γ ||-<l> tSnd p ≅ tSnd q : G[(tFst p)..]] ->
    [Γ ||-<l> p ≅ q : tSig F G].
  Proof.
    intros hp hq hfst hsnd.
    pose proof hp as [R [h hRp]].
    assert (hΣ : [Γ ||-<l> tSig F G]) by (exists R; exact h).
    pose proof (LogRel_irrel_tm hq h) as hRq.
    destruct (LogRel_sig_inv h) as [ΣA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΣA) whnf_tSig) as eR.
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
    (* A reducible term of the Σ type is reducibly equal to its normal
       form. *)
    assert (hnf : forall t, R t t -> exists nt,
      inhabited ([Γ |- t :⤳*: nt : tSig F G]) /\ isLRPair ΣA RA RB nt /\
      [Γ ||-<l> t ≅ nt : tSig F G]).
    { intros t ht; pose proof ht as ht'; apply hE in ht'.
      destruct ht' as [nt nt' redt redt' pairt pairt' eqt fstt sndt].
      assert (e : nt = nt').
      { destruct (isLRPairProp_whnf pairt) as [w]; destruct (isLRPairProp_whnf pairt') as [w'].
        eapply redtmwf_det; eassumption. }
      subst nt'; exists nt; split; [|split; [exact pairt|]].
      - unfold outTy in redt; rewrite eD, eC in redt; constructor; exact redt.
      - exists R; split; [exact h|]; apply hE; exists nt nt.
        + exact redt.
        + exact (redtmwf_refl (tmr_wf_r redt)).
        + exact pairt.
        + exact pairt.
        + exact eqt.
        + exact fstt.
        + exact sndt. }
    destruct (hnf p hRp) as [np [[redp] [pairp hpnp]]].
    destruct (hnf q hRq) as [nq [[redq] [pairq hqnq]]].
    (* The projections of the normal forms, in every weakening. *)
    assert (hparts : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      [Δ ||-<l> tFst np⟨ρ⟩ ≅ tFst nq⟨ρ⟩ : F⟨ρ⟩] /\
      [Δ ||-<l> tSnd np⟨ρ⟩ ≅ tSnd nq⟨ρ⟩ : G[tFst np⟨ρ⟩ .: (ρ >> tRel)]]).
    { intros Δ ρ wfΔ.
      pose proof (RedTmEq_wk ρ wfΔ hpnp) as hp1.
      pose proof (RedTmEq_wk ρ wfΔ hqnq) as hq1.
      pose proof (RedTmEq_wk ρ wfΔ hfst) as hf1.
      pose proof (RedTmEq_wk ρ wfΔ hsnd) as hs1.
      pose proof (RedTyEq_wk ρ wfΔ hΣ) as hΣ1.
      rewrite <- wk_sig in hp1, hq1, hΣ1.
      replace G[(tFst p)..]⟨ρ⟩ with G⟨wk_up F ρ⟩[(tFst p⟨ρ⟩)..] in hs1
        by (now bsimpl).
      replace G[tFst np⟨ρ⟩ .: (ρ >> tRel)]
        with G⟨wk_up F ρ⟩[(tFst np⟨ρ⟩)..] by (now bsimpl).
      exact (sig_ext_parts hΣ1 hp1 hq1 hf1 hs1). }
    (* Reducible pairs are well-typed ones. *)
    destruct (escape_RedTyEq (RedTyEq_sig_dom hΣ)) as [[tyF _ _]].
    destruct (RedTyEq_sig_wf hΣ) as [[tyG _]].
    pose proof (wfc_wft tyF) as wfΓ.
    assert (hwf : forall k, isLRPair ΣA RA RB k -> inhabited (isWfPair Γ F G k)).
    { intros k [A' B' a b tyA' cA' tyB' cB' ha hb|k' hk].
      - pose proof (ha Γ wk_id wfΓ) as ra.
        pose proof (hRA _ _ _ _ wfΓ ra) as ha0.
        pose proof (hRB' _ _ _ _ _ _ wfΓ ra (hb Γ wk_id wfΓ)) as hb0.
        rewrite !wk_id_ren_on in ha0, hb0.
        replace G[a .: ((wk_id (Γ := Γ)) >> tRel)] with G[a..] in hb0
          by (now bsimpl).
        destruct (escape_RedTmEq ha0) as [[tya _ _]].
        destruct (escape_RedTmEq hb0) as [[tyb _ _]].
        destruct (escape_RedTyEq (RedTyEq_sig_cod hΣ ha0)) as [[tyGa _ _]].
        rewrite eD in cA'; rewrite eC in cB'.
        constructor; apply PairWfPair; assumption.
      - unfold outTy in hk; rewrite eD, eC in hk.
        constructor; apply NeWfPair; exact hk. }
    destruct (hwf _ pairp) as [wfp]; destruct (hwf _ pairq) as [wfq].
    destruct (sig_ext_parts hΣ hpnp hqnq hfst hsnd) as [hf0 hs0].
    destruct (escape_RedTmEq hf0) as [[_ _ cf]].
    destruct (escape_RedTmEq hs0) as [[_ _ cs]].
    exists R; split; [exact h|]; apply hE; exists np nq.
    all: try (unfold outTy; rewrite eD, eC).
    - exact redp.
    - exact redq.
    - exact pairp.
    - exact pairq.
    - exact (convtm_eta_sig tyF tyG (tmr_wf_r redp) wfp (tmr_wf_r redq) wfq cf cs).
    - intros Δ ρ wfΔ; exact (hRA' _ _ _ _ wfΔ (proj1 (hparts Δ ρ wfΔ))).
    - intros Δ ρ wfΔ.
      apply (hRB _ _ _ _ _ _ wfΔ (hRA' _ _ _ _ wfΔ (proj1 (hparts Δ ρ wfΔ)))).
      exact (proj2 (hparts Δ ρ wfΔ)).
  Qed.

  (** ** η *)

  Theorem RedTmEq_pair_eta {l Γ F G p} :
    [Γ ||-<l> p : tSig F G] ->
    [Γ ||-<l> tPair F G (tFst p) (tSnd p) ≅ p : tSig F G].
  Proof.
    exact (LogRelIntroSigmaEtaProp.pair_eta_prop
      (Sig := tSig) (Pair := tPair) (Fst := tFst) (Snd := tSnd)
      RedTyEq RedTmEq
      (fun _ _ _ _ _ h => RedTmEq_sym h) (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h')
      (fun _ _ _ _ _ _ h h' => RedTmEq_conv h h')
      (fun _ _ _ _ _ _ _ _ h h' => RedTyEq_sig_cod h h')
      (fun _ _ _ _ _ _ h => RedTmEq_fst h) (fun _ _ _ _ _ _ h => RedTmEq_snd h)
      (fun _ _ _ _ h => escape_RedTyEq h) (fun _ _ _ _ _ h => escape_RedTmEq h)
      (fun _ _ _ _ _ h => let 'ex_intro _ R (conj h' _) := h in ex_intro _ R h')
      (fun _ _ _ _ _ _ h => RedTyEq_sig_wf h) (fun _ _ _ _ _ _ h => RedTyEq_sig_dom h)
      (fun _ _ _ _ _ _ _ h r r' => RedTmEq_redSubst h r r')
      (fun _ _ _ _ _ tA tB ta tb => redtm_fst_beta tA tB ta tb)
      (fun _ _ _ _ _ tA tB ta tb => redtm_snd_beta tA tB ta tb)
      (fun _ _ _ h => redtm_refl h)
      (fun _ _ _ _ _ _ _ _ _ _ h ha hb => RedTmEq_pair h ha hb)
      (fun _ _ _ _ _ _ hp hq hf hs => RedTmEq_sig_ext hp hq hf hs)).
  Qed.

End SigmaEta.
