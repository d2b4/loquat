(** Reducible pairs of D5: the projections of a pair of reducibly equal
    components are reducibly equal to them, and such pairs are reducibly
    equal at their Σ type.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/SigmaPair.v at commit
    9ca549d: pairFstRed, pairSndRed, mkPair_isLRPair, pairSigRedTm and
    pairCongRed.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.SigmaPair,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Irrelevance, .Symmetry,
    .Transitivity, .Weakening, .Reduction, .Inversion, .Conversion,
    MLTTTarget.LogicalRelation.Introductions.Sigma.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Symmetry Transitivity Weakening Reduction Inversion Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Sigma.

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
      destruct (RedTyEq_sig_wf hΣ) as [[tyB tyB']].
      destruct (escape_RedTyEq (RedTyEq_sig_dom hΣ)) as [[tyA tyA' cA]].
      destruct (escape_RedTyEq (RedTyEq_sig_cod hΣ ha)) as [[_ _ cB]].
      destruct (escape_RedTmEq ha) as [[tya tya' _]].
      destruct (escape_RedTmEq hb) as [[tyb tyb' _]].
      eapply RedTmEq_redSubst; [exact ha| |].
      - eapply redtm_fst_beta; eassumption.
      - eapply redtm_conv; [|symmetry; exact cA].
        eapply redtm_fst_beta; [exact tyA'|exact tyB'| |].
        + eapply ty_conv; [exact tya'|exact cA].
        + eapply ty_conv; [exact tyb'|exact cB].
    Qed.

    Lemma pair_snd :
      [Γ ||-<l> tSnd (tPair A B a b) ≅ tSnd (tPair A' B' a' b')
        : B[(tFst (tPair A B a b))..]].
    Proof.
      destruct (RedTyEq_sig_wf hΣ) as [[tyB tyB']].
      destruct (escape_RedTyEq (RedTyEq_sig_dom hΣ)) as [[tyA tyA' cA]].
      destruct (escape_RedTyEq (RedTyEq_sig_cod hΣ ha)) as [[_ _ cB]].
      destruct (escape_RedTyEq (RedTyEq_sig_cod hΣ pair_fst)) as [[_ _ cBf]].
      destruct (escape_RedTmEq ha) as [[tya tya' _]].
      destruct (escape_RedTmEq hb) as [[tyb tyb' _]].
      pose proof (redtm_fst_beta tyA tyB tya tyb) as fL.
      assert (hfa : [Γ ||-<l> tFst (tPair A B a b) ≅ a : A]).
      { eapply RedTmEq_redSubst; [exact (RedTmEq_refl_l ha)|exact fL|].
        apply redtm_refl, tya. }
      eapply RedTmEq_redSubst.
      - eapply RedTmEq_conv; [|exact hb].
        exact (RedTyEq_sig_cod (RedTyEq_refl_l hΣ) hfa).
      - eapply redtm_snd_beta; eassumption.
      - eapply redtm_conv; [|symmetry; exact cBf].
        eapply redtm_snd_beta; [exact tyA'|exact tyB'| |].
        + eapply ty_conv; [exact tya'|exact cA].
        + eapply ty_conv; [exact tyb'|exact cB].
    Qed.

  End Pair.

  Lemma subst_wk_up {Γ Δ} (A B x : term) (ρ : Δ ≤ Γ) :
    B⟨wk_up A ρ⟩[x..] = B[x .: (ρ >> tRel)].
  Proof. now bsimpl. Qed.

  (** The second components, in every weakening. *)
  Lemma pair_wk {l Γ Δ A B a b b'} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ ||-<l> b ≅ b' : B[a..]] ->
    [Δ ||-<l> b⟨ρ⟩ ≅ b'⟨ρ⟩ : B⟨wk_up A ρ⟩[a⟨ρ⟩..]].
  Proof.
    intros wfΔ hb; pose proof (RedTmEq_wk ρ wfΔ hb) as h.
    replace (B⟨wk_up A ρ⟩[a⟨ρ⟩..]) with B[a..]⟨ρ⟩ by (now bsimpl).
    exact h.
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
    assert (hRA : forall Δ (ρ : Δ ≤ Γ) x y, [|- Δ] ->
      [Δ ||-<l> x ≅ y : A⟨ρ⟩] -> RA Δ ρ x y).
    { intros Δ ρ x y wfΔ hxy; pose proof (hdom Δ ρ wfΔ) as hd.
      rewrite <- eDR in hd; exact (LogRel_irrel_tm hxy hd). }
    assert (hRB : forall Δ (ρ : Δ ≤ Γ) x y t u (wfΔ : [|- Δ]) (hxy : RA Δ ρ x y),
      [Δ ||-<l> t ≅ u : B[x .: (ρ >> tRel)]] -> RB Δ ρ x y t u).
    { intros Δ ρ x y t u wfΔ hxy htu; pose proof (hcod Δ x y ρ wfΔ hxy) as hc.
      rewrite <- eCR in hc; exact (LogRel_irrel_tm htu hc). }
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
        * rewrite <- subst_wk_up with (A := A).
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
        * rewrite <- subst_wk_up with (A := A).
          exact (pair_wk ρ wfΔ hb').
    - eapply convtm_eta_sig; [exact tyA|exact tyB|exact tyL| |exact tyR| |exact cfst|exact csnd].
      + exact (PairWfPair _ _ _ A B a b tyA (lrefl cA) tya tyBa tyBa (lrefl cB) tyb).
      + exact (PairWfPair _ _ _ A' B' a' b' tyA' cA tya' tyBa' tyB'a' cB' tyb'a').
    - exact hfst.
    - intros Δ ρ wfΔ; apply (hRB _ _ _ _ _ _ wfΔ (hfst Δ ρ wfΔ)).
      rewrite <- subst_wk_up with (A := A).
      exact (pair_snd (RedTyEq_wk ρ wfΔ hΣ) (RedTmEq_wk ρ wfΔ ha)
        (pair_wk (A := A) ρ wfΔ hb)).
  Qed.

End SigmaPair.
