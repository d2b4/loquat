(** Reducible pairs of D5: the projections of a pair of reducibly equal
    components are reducibly equal to them, and such pairs are reducibly
    equal at their Σ type (section SigmaPair); and their extensionality,
    reducible terms of a Σ type whose projections are reducibly equal
    being reducibly equal, so that the η-expansion of a reducible pair
    is reducibly equal to it (section SigmaEta). The projections and the
    second components under a weakening are instances of LibLogRel's
    LogRelIntroSigmaPairProp.v, extensionality of its
    LogRelIntroSigExtProp.v and the η-expansion of its
    LogRelIntroSigmaEtaProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit
    9ca549d: pairFstRed, pairSndRed, mkPair_isLRPair, pairSigRedTm and
    pairCongRed; and sigEtaRed, with the projections given at the
    identity weakening and transported to every weakening through the
    normal forms, and theories/Validity/Introductions/Sigma.v
    (sigEtaValid), stated here for the relation.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.SigmaPair,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Symmetry Weakening Neutral Reduction Inversion Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Sigma.
From Loquat.LibLogRel Require Import LogRelTransitivityParamProp.
From Loquat.LibLogRel Require LogRelIntroSigmaPairProp LogRelIntroParamPartsProp
  LogRelIntroSigmaEtaProp LogRelIntroSigExtProp.

Section SigmaPair.
  Context `{GenericTypingProperties}.

  (** The codomains of a reducible Σ type are well-formed. *)
  Lemma RedTyEq_sig_wf {l Γ A A' B B'} :
    [Γ ||-<l> tSig A B ≅ tSig A' B'] ->
    inhabited ([Γ ,, A |- B] × [Γ ,, A' |- B']).
  Proof.
    intros [R h].
    destruct (LogRel_sig_inv h) as [ΣA [RA [RB [eD [eC _]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΣA) whnf_tSig) as eR.
    injection eR as eDR eCR.
    pose proof (codTyL _ _ _ _ ΣA) as tyB; pose proof (codTyR _ _ _ _ ΣA) as tyB'.
    rewrite eD, eC in tyB; rewrite <- eDR, <- eCR in tyB'.
    constructor; exact (tyB, tyB').
  Qed.

  Section Pair.
    Context {l Γ A A' B B' a a' b b'}
      (hΣ : [Γ ||-<l> tSig A B ≅ tSig A' B'])
      (ha : [Γ ||-<l> a ≅ a' : A])
      (hb : [Γ ||-<l> b ≅ b' : B[a..]]).

    Lemma pair_fst :
      [Γ ||-<l> tFst (tPair A B a b) ≅ tFst (tPair A' B' a' b') : A].
    Proof.
      exact (LogRelIntroSigmaPairProp.pair_fst_prop (Sig := tSig) (Pair := tPair) (Fst := tFst) (Snd := tSnd)
        RedTyEq RedTmEq
        (fun _ _ _ _ _ _ h => RedTyEq_sig_wf h) (fun _ _ _ _ _ _ h => RedTyEq_sig_dom h)
        (fun _ _ _ _ _ _ _ _ h h' => RedTyEq_sig_cod h h')
        (fun _ _ _ _ _ tA tB ta tb => redtm_fst_beta tA tB ta tb)
        (fun _ _ _ _ _ tA tB ta tb => redtm_snd_beta tA tB ta tb)
        (fun _ _ _ _ _ r c => redtm_conv r c) (fun _ _ _ h => redtm_refl h)
        (fun _ _ _ _ h c => ty_conv h c) (fun _ _ _ c => CRelationClasses.symmetry c) hΣ ha hb).
    Qed.

    Lemma pair_snd :
      [Γ ||-<l> tSnd (tPair A B a b) ≅ tSnd (tPair A' B' a' b')
        : B[(tFst (tPair A B a b))..]].
    Proof.
      exact (LogRelIntroSigmaPairProp.pair_snd_prop (Sig := tSig) (Pair := tPair) (Fst := tFst) (Snd := tSnd)
        RedTyEq RedTmEq
        (fun _ _ _ _ _ _ h => RedTyEq_sig_wf h) (fun _ _ _ _ _ _ h => RedTyEq_sig_dom h)
        (fun _ _ _ _ _ _ _ _ h h' => RedTyEq_sig_cod h h')
        (fun _ _ _ _ _ tA tB ta tb => redtm_fst_beta tA tB ta tb)
        (fun _ _ _ _ _ tA tB ta tb => redtm_snd_beta tA tB ta tb)
        (fun _ _ _ _ _ r c => redtm_conv r c) (fun _ _ _ h => redtm_refl h)
        (fun _ _ _ _ h c => ty_conv h c) (fun _ _ _ c => CRelationClasses.symmetry c) hΣ ha hb).
    Qed.

  End Pair.

  (** The second components, in every weakening. *)
  Lemma pair_wk {l Γ Δ A B a b b'} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ ||-<l> b ≅ b' : B[a..]] ->
    [Δ ||-<l> b⟨ρ⟩ ≅ b'⟨ρ⟩ : B⟨wk_up A ρ⟩[a⟨ρ⟩..]].
  Proof.
    exact (LogRelIntroSigmaPairProp.pair_wk_prop RedTyEq RedTmEq
 ρ).
  Qed.

  (** ** Pairs *)

  Theorem RedTmEq_pair {l Γ A A' B B' a a' b b'} :
    [Γ ||-<l> tSig A B ≅ tSig A' B'] -> [Γ ||-<l> a ≅ a' : A] ->
    [Γ ||-<l> b ≅ b' : B[a..]] ->
    [Γ ||-<l> tPair A B a b ≅ tPair A' B' a' b' : tSig A B].
  Proof.
    intros hΣ ha hb.
    pose proof (RedTyEq_refl_l hΣ) as hΣl.
    destruct (RedTyEq_sig_wf hΣ) as [[tyB tyB']].
    destruct (escape_RedTyEq hΣ) as [[_ _ cΣ]].
    destruct (escape_RedTyEq (RedTyEq_sig_dom hΣ)) as [[tyA tyA' cA]].
    destruct (escape_RedTmEq ha) as [[tya tya' _]].
    destruct (escape_RedTmEq hb) as [[tyb tyb' _]].
    pose proof (RedTmEq_refl_l (RedTmEq_sym ha)) as ha'.
    pose proof (RedTmEq_conv (RedTyEq_sig_cod hΣl (RedTmEq_sym ha))
      (RedTmEq_refl_l (RedTmEq_sym hb))) as hb'.
    destruct (escape_RedTyEq (RedTyEq_sig_cod hΣ ha)) as [[tyBa _ cB]].
    destruct (escape_RedTyEq (RedTyEq_sig_cod hΣ ha')) as [[tyBa' tyB'a' cB']].
    destruct (escape_RedTmEq hb') as [[tyb'a' _ _]].
    destruct (escape_RedTmEq (pair_fst hΣ ha hb)) as [[_ _ cfst]].
    destruct (escape_RedTmEq (pair_snd hΣ ha hb)) as [[_ _ csnd]].
    pose proof (ty_pair tyA tyB tya tyb) as tyL.
    pose proof (ty_conv (ty_pair tyA' tyB' (ty_conv tya' cA) (ty_conv tyb' cB))
      ltac:(symmetry; exact cΣ)) as tyR.
    destruct hΣl as [R h]; exists R; split; [exact h|].
    destruct (LogRel_sig_inv h) as [ΣA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    pose proof (redtywf_whnf (redR _ _ _ _ ΣA) whnf_tSig) as eR.
    injection eR as eDR eCR.
    apply hE.
    (* The relations of the parts are reducible equality. *)
    rewrite <- eDR in hdom; rewrite <- eCR in hcod.
    pose proof (LogRelIntroParamPartsProp.param_tm_dom LogRel hdom
      (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')) as hRA.
    pose proof (LogRelIntroParamPartsProp.param_tm_cod LogRel hcod
      (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')) as hRB.
    (* The projections, in every weakening. *)
    assert (hfst : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      RA Δ ρ (tFst (tPair A B a b)⟨ρ⟩) (tFst (tPair A' B' a' b')⟨ρ⟩)).
    { intros Δ ρ wfΔ; apply hRA; [exact wfΔ|].
      exact (pair_fst (RedTyEq_wk ρ wfΔ hΣ) (RedTmEq_wk ρ wfΔ ha)
        (pair_wk (A := A) ρ wfΔ hb)). }
    unshelve eapply (Build_SigRedTmEq _ _ _ _ _ _ _ _
      (tPair A B a b) (tPair A' B' a' b')).
    all: try (unfold outTy; rewrite eD, eC).
    - apply redtmwf_refl, tyL.
    - apply redtmwf_refl, tyR.
    - apply PairLRPair.
      + exact tyA.
      + rewrite eD; eapply lrefl; exact cA.
      + exact tyBa.
      + rewrite eC; eapply lrefl; exact cB.
      + intros Δ ρ wfΔ; apply hRA; [exact wfΔ|].
        exact (RedTmEq_wk ρ wfΔ (RedTmEq_refl_l ha)).
      + intros Δ ρ wfΔ; apply hRB; [exact wfΔ| |].
        * apply hRA; [exact wfΔ|].
          exact (RedTmEq_wk ρ wfΔ (RedTmEq_refl_l ha)).
        * rewrite (subst1_ren_wk_up (A := A) ρ).
          exact (pair_wk ρ wfΔ (RedTmEq_refl_l hb)).
    - apply PairLRPair.
      + exact tyA'.
      + rewrite eD; exact cA.
      + exact tyB'a'.
      + rewrite eC; exact cB'.
      + intros Δ ρ wfΔ; apply hRA; [exact wfΔ|].
        exact (RedTmEq_wk ρ wfΔ ha').
      + intros Δ ρ wfΔ; apply hRB; [exact wfΔ| |].
        * apply hRA; [exact wfΔ|]; exact (RedTmEq_wk ρ wfΔ ha').
        * rewrite (subst1_ren_wk_up (A := A) ρ).
          exact (pair_wk ρ wfΔ hb').
    - eapply convtm_eta_sig; [exact tyA|exact tyB|exact tyL| |exact tyR| |exact cfst|exact csnd].
      + exact (PairWfPair _ _ _ A B a b tyA (lrefl cA) tya tyBa tyBa (lrefl cB) tyb).
      + exact (PairWfPair _ _ _ A' B' a' b' tyA' cA tya' tyBa' tyB'a' cB' tyb'a').
    - exact hfst.
    - intros Δ ρ wfΔ; apply (hRB _ _ _ _ _ _ wfΔ (hfst Δ ρ wfΔ)).
      rewrite (subst1_ren_wk_up (A := A) ρ).
      exact (pair_snd (RedTyEq_wk ρ wfΔ hΣ) (RedTmEq_wk ρ wfΔ ha)
        (pair_wk (A := A) ρ wfΔ hb)).
  Qed.

End SigmaPair.

Section SigmaEta.
  Context `{GenericTypingProperties}.

  (** ** Extensionality of pairs *)

  Theorem RedTmEq_sig_ext {l Γ F G p q} :
    [Γ ||-<l> p : tSig F G] -> [Γ ||-<l> q : tSig F G] ->
    [Γ ||-<l> tFst p ≅ tFst q : F] ->
    [Γ ||-<l> tSnd p ≅ tSnd q : G[(tFst p)..]] ->
    [Γ ||-<l> p ≅ q : tSig F G].
  Proof.
    exact (LogRelIntroSigExtProp.RedTmEq_sig_ext_prop LogRel
      (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel h h')
      (fun _ _ _ _ _ _ h => LogRel_sig_inv h) (fun _ _ _ _ _ r => sig_red_inj r)
      (fun _ _ _ _ _ _ h => RedTyEq_sig_dom h)
      (fun _ _ _ _ _ _ _ _ h h' => RedTyEq_sig_cod h h')
      (fun _ _ _ _ _ _ h => let 'inhabits (a, _) := RedTyEq_sig_wf h in inhabits a)
      (fun _ _ _ _ _ _ h => RedTmEq_fst h) (fun _ _ _ _ _ _ h => RedTmEq_snd h)
      (fun _ _ _ _ _ _ _ h => isLRPairProp_whnf h)
      (fun _ _ _ _ _ _ w w' r r' => redtmwf_det w w' r r')
      (fun _ _ _ h => redtmwf_refl h)
      (fun _ _ _ _ _ tA tB tp wp tq wq cf cs => convtm_eta_sig tA tB tp wp tq wq cf cs)).
  Qed.

  (** ** η *)

  Theorem RedTmEq_pair_eta {l Γ F G p} :
    [Γ ||-<l> p : tSig F G] ->
    [Γ ||-<l> tPair F G (tFst p) (tSnd p) ≅ p : tSig F G].
  Proof.
    exact (LogRelIntroSigmaEtaProp.pair_eta_prop
      (Sig := tSig) (Pair := tPair) (Fst := tFst) (Snd := tSnd)
      RedTyEq RedTmEq
      (fun _ _ _ _ _ _ _ _ h h' => RedTyEq_sig_cod h h')
      (fun _ _ _ _ _ _ h => RedTmEq_fst h) (fun _ _ _ _ _ _ h => RedTmEq_snd h)
      (fun _ _ _ _ _ h => let 'ex_intro _ R (conj h' _) := h in ex_intro _ R h')
      (fun _ _ _ _ _ _ h => RedTyEq_sig_wf h) (fun _ _ _ _ _ _ h => RedTyEq_sig_dom h)
      (fun _ _ _ _ _ tA tB ta tb => redtm_fst_beta tA tB ta tb)
      (fun _ _ _ _ _ tA tB ta tb => redtm_snd_beta tA tB ta tb)
      (fun _ _ _ h => redtm_refl h)
      (fun _ _ _ _ _ _ _ _ _ _ h ha hb => RedTmEq_pair h ha hb)
      (fun _ _ _ _ _ _ hp hq hf hs => RedTmEq_sig_ext hp hq hf hs)).
  Qed.

End SigmaEta.
