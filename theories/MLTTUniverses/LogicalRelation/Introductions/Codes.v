(** Reducible codes of D3's universes, dependent products and dependent
    sums: each is a reducible term of [U j] when its parts are, the
    lifts of a code reducing to the code of the lifts of its parts.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Universe.v and
    theories/LogicalRelation/InstKripke.v at commit 9ca549d, its
    UnivEq and instKripkeFam, for D3's Tarski codes.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Escape, .Symmetry, .Transitivity,
    .Reduction, .Neutral, .Conversion,
    MLTTUniverses.LogicalRelation.Introductions.Universe, .Pi, .Sigma,
    Stdlib.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Stdlib Require Import Lia.
From Loquat.MLTTUniverses.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion.
From Loquat.MLTTUniverses.LogicalRelation.Introductions Require Import
  Universe Pi Sigma.

Section Codes.
  Context `{GenericTypingProperties}.

  (** ** Universes *)

  Theorem RedTmEq_cU {l Γ j k} :
    [|- Γ] -> k < j -> j < l -> [Γ ||-<l> cU j k : U j].
  Proof.
    intros wfΓ hk hj.
    assert (hkn : forall n, k < n + j) by (intros; lia).
    pose proof (redtmwf_lifts (a := cU j k) (fun n => cU (n + j) k)
      (inhabits (redtmwf_refl (ty_cU wfΓ hk)))
      (fun n => inhabits (ty_cU wfΓ (hkn n)))
      (fun n => inhabits (redtm_liftU wfΓ (hkn n)))) as r.
    refine (RedTmEq_U_intro_red _ _ (fun _ => U k) (fun _ => U k) hj r r
      (fun _ => UCode) (fun _ => UCode) _ _ _ _).
    - intros n; constructor; apply convtm_cU; [exact wfΓ|apply hkn].
    - intros n; constructor; apply redty_elU; [exact wfΓ|apply hkn].
    - intros n; constructor; apply redty_elU; [exact wfΓ|apply hkn].
    - intros; exact (RedTyEq_U wfΓ hk).
  Qed.

  (** ** Families of codes *)

  Section Family.
    Context {l j Γ a a' b b'} (wfΓ : [|- Γ]) (hj : j < l)
      (ha : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a⟨ρ⟩ ≅ a'⟨ρ⟩ : U j])
      (hb : forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] ->
        [Δ ||-<j> t ≅ u : (tEl a)⟨ρ⟩] ->
        [Δ ||-<l> b[t .: (ρ >> tRel)] ≅ b'[u .: (ρ >> tRel)] : U j]).

    (** The decodings of the domains, in every weakening. *)
    Lemma codeKripkeEl :
      forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<j> (tEl a)⟨ρ⟩ ≅ (tEl a')⟨ρ⟩].
    Proof. intros Δ ρ wfΔ; exact (RedTmEq_U_El (ha Δ ρ wfΔ)). Qed.

    Lemma codeKripke : [Γ ||-<l> a ≅ a' : U j].
    Proof.
      pose proof (ha Γ wk_id wfΓ) as h; rewrite 2!wk_id_ren_on in h; exact h.
    Qed.

    (** The codomains are related over any type convertible to the
        domain's decoding. *)
    Lemma codeKripkeFam_at {F} :
      [Γ |- F] -> [Γ |- F ≅ tEl a] -> [Γ ,, F ||-<l> b ≅ b' : U j].
    Proof.
      intros tyF cF.
      assert (wfΓF : [|- Γ ,, F]) by (apply wfc_cons; assumption).
      pose proof (RedTyEq_refl_l (codeKripkeEl _ (@wk1 Γ F) wfΓF)) as hF1.
      assert (c : [Γ ,, F |- F⟨↑⟩ ≅ (tEl a)⟨@wk1 Γ F⟩]).
      { pose proof (convty_wk (@wk1 Γ F) wfΓF cF) as c.
        rewrite !wk1_ren_on in c; rewrite !wk1_ren_on; exact c. }
      pose proof (hb _ _ _ (@wk1 Γ F) wfΓF (RedTmEq_var0 hF1 c tyF))
        as hinst.
      rewrite 2!var0_wk1_id in hinst; exact hinst.
    Qed.

    (** The typings and conversions that the codes' rules ask for. *)
    Lemma codeFam_wf : inhabited ([Γ |- a : U j] × [Γ |- a' : U j] ×
      [Γ |- a ≅ a' : U j] × [Γ ,, tEl a |- b : U j] ×
      [Γ ,, tEl a' |- b' : U j] × [Γ ,, tEl a |- b ≅ b' : U j]).
    Proof.
      destruct (escape_RedTmEq codeKripke) as [[tya tya' caa']].
      destruct (escape_RedTyEq (RedTmEq_U_El codeKripke))
        as [[wfEl wfEl' cEl]].
      destruct (escape_RedTmEq (codeKripkeFam_at wfEl
        ltac:(etransitivity; [exact cEl|symmetry; exact cEl])))
        as [[tyb _ cbb']].
      destruct (escape_RedTmEq (codeKripkeFam_at wfEl'
        ltac:(symmetry; exact cEl))) as [[_ tyb' _]].
      repeat constructor; assumption.
    Qed.

    (** The decodings of the codomains at reducibly equal arguments. *)
    Lemma codeKripkeElFam :
      forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<j> t ≅ u : (tEl a)⟨ρ⟩] ->
        [Δ ||-<j> (tEl b)[t .: (ρ >> tRel)] ≅ (tEl b')[u .: (ρ >> tRel)]].
    Proof.
      intros Δ t u ρ wfΔ htu; exact (RedTmEq_U_El (hb Δ t u ρ wfΔ htu)).
    Qed.

    (** The decodings of the lifts of the domains, in every weakening. *)
    Lemma codeKripkeElLifts n m :
      forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        [Δ ||-<j> (tEl (lifts n a))⟨ρ⟩ ≅ (tEl (lifts m a'))⟨ρ⟩].
    Proof.
      intros Δ ρ wfΔ; rewrite 2!el_lifts_wk.
      exact (RedTmEq_U_El_lifts n m (ha Δ ρ wfΔ)).
    Qed.

    Lemma codeKripkeElLifts_l n :
      forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        [Δ ||-<j> (tEl a)⟨ρ⟩ ≅ (tEl (lifts n a))⟨ρ⟩].
    Proof.
      intros Δ ρ wfΔ; exact (RedTyEq_trans (codeKripkeElLifts 0 0 Δ ρ wfΔ)
        (RedTyEq_sym (codeKripkeElLifts n 0 Δ ρ wfΔ))).
    Qed.

    (** The decodings of the lifts of the codomains, at reducibly equal
        arguments. *)
    Lemma codeKripkeElFamLifts n m :
      forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] ->
        [Δ ||-<j> t ≅ u : (tEl (lifts n a))⟨ρ⟩] ->
        [Δ ||-<j> (tEl (lifts n b))[t .: (ρ >> tRel)] ≅
          (tEl (lifts m b'))[u .: (ρ >> tRel)]].
    Proof.
      intros Δ t u ρ wfΔ htu; rewrite 2!el_lifts_subst.
      apply (RedTmEq_U_El_lifts (l := l) n m), (hb Δ t u ρ wfΔ).
      exact (RedTmEq_conv (l' := j) (codeKripkeElLifts_l n Δ ρ wfΔ) htu).
    Qed.

    (** The typings and conversions that the lifts of the codes' rules
        ask for. *)
    Lemma codeFam_lifts_wf n : inhabited (
      [Γ |- lifts n a : U (n + j)] × [Γ |- lifts n a' : U (n + j)] ×
      [Γ |- lifts n a ≅ lifts n a' : U (n + j)] ×
      [Γ ,, tEl (lifts n a) |- lifts n b : U (n + j)] ×
      [Γ ,, tEl (lifts n a') |- lifts n b' : U (n + j)] ×
      [Γ ,, tEl (lifts n a) |- lifts n b ≅ lifts n b' : U (n + j)]).
    Proof.
      destruct (escape_RedTmEq codeKripke) as [[tya tya' _]].
      destruct (RedTmEq_U_conv_lifts n codeKripke) as [caa'].
      pose proof (RedTmEq_U_El codeKripke) as hEl.
      destruct (escape_RedTyEq (RedTyEq_trans hEl
        (RedTyEq_sym (RedTmEq_U_El_lifts n 0 codeKripke)))) as [[_ wfL cL]].
      destruct (escape_RedTyEq (RedTmEq_U_El_lifts 0 n codeKripke))
        as [[_ wfR cR]].
      pose proof (codeKripkeFam_at wfL ltac:(symmetry; exact cL)) as hL.
      destruct (escape_RedTmEq hL) as [[tyb _ _]].
      destruct (RedTmEq_U_conv_lifts n hL) as [cbb'].
      destruct (escape_RedTmEq (codeKripkeFam_at wfR ltac:(symmetry; exact cR)))
        as [[_ tyb' _]].
      repeat constructor;
        [exact (ty_lifts n tya)|exact (ty_lifts n tya')|exact caa'
        |exact (ty_lifts n tyb)|exact (ty_lifts n tyb')|exact cbb'].
    Qed.

  End Family.

  (** ** Dependent products and sums *)

  Theorem RedTmEq_cProd {l j Γ a a' b b'} :
    [|- Γ] -> j < l ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a⟨ρ⟩ ≅ a'⟨ρ⟩ : U j]) ->
    (forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<j> t ≅ u : (tEl a)⟨ρ⟩] ->
      [Δ ||-<l> b[t .: (ρ >> tRel)] ≅ b'[u .: (ρ >> tRel)] : U j]) ->
    [Γ ||-<l> cProd a b ≅ cProd a' b' : U j].
  Proof.
    intros wfΓ hj ha hb.
    assert (hred : forall a b, (forall n, inhabited
      ([Γ |- lifts n a : U (n + j)] × [Γ ,, tEl (lifts n a) |- lifts n b : U (n + j)])) ->
      forall n, inhabited
        ([Γ |- lifts n (cProd a b) :⤳*: cProd (lifts n a) (lifts n b) : U (n + j)])).
    { intros a0 b0 h; apply (redtmwf_lifts (fun n => cProd (lifts n a0) (lifts n b0))).
      - destruct (h 0) as [[tya tyb]].
        exact (inhabits (redtmwf_refl (ty_cProd tya tyb))).
      - intros n; destruct (h n) as [[tya tyb]].
        exact (inhabits (ty_cProd tya tyb)).
      - intros n; destruct (h n) as [[tya tyb]].
        exact (inhabits (redtm_liftProd tya tyb)). }
    refine (RedTmEq_U_intro_red _ _
      (fun n => tProd (tEl (lifts n a)) (tEl (lifts n b)))
      (fun n => tProd (tEl (lifts n a')) (tEl (lifts n b'))) hj
      (hred a b _) (hred a' b' _) (fun _ => ProdCode) (fun _ => ProdCode) _ _ _ _).
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; split; assumption.
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; split; assumption.
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; apply convtm_cProd; assumption.
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; eapply redty_elProd; eassumption.
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; eapply redty_elProd; eassumption.
    - intros n m; exact (RedTyEq_prod wfΓ (codeKripkeElLifts ha n m)
        (codeKripkeElFamLifts ha hb n m)).
  Qed.

  Theorem RedTmEq_cSig {l j Γ a a' b b'} :
    [|- Γ] -> j < l ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a⟨ρ⟩ ≅ a'⟨ρ⟩ : U j]) ->
    (forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<j> t ≅ u : (tEl a)⟨ρ⟩] ->
      [Δ ||-<l> b[t .: (ρ >> tRel)] ≅ b'[u .: (ρ >> tRel)] : U j]) ->
    [Γ ||-<l> cSig a b ≅ cSig a' b' : U j].
  Proof.
    intros wfΓ hj ha hb.
    assert (hred : forall a b, (forall n, inhabited
      ([Γ |- lifts n a : U (n + j)] × [Γ ,, tEl (lifts n a) |- lifts n b : U (n + j)])) ->
      forall n, inhabited
        ([Γ |- lifts n (cSig a b) :⤳*: cSig (lifts n a) (lifts n b) : U (n + j)])).
    { intros a0 b0 h; apply (redtmwf_lifts (fun n => cSig (lifts n a0) (lifts n b0))).
      - destruct (h 0) as [[tya tyb]].
        exact (inhabits (redtmwf_refl (ty_cSig tya tyb))).
      - intros n; destruct (h n) as [[tya tyb]].
        exact (inhabits (ty_cSig tya tyb)).
      - intros n; destruct (h n) as [[tya tyb]].
        exact (inhabits (redtm_liftSig tya tyb)). }
    refine (RedTmEq_U_intro_red _ _
      (fun n => tSig (tEl (lifts n a)) (tEl (lifts n b)))
      (fun n => tSig (tEl (lifts n a')) (tEl (lifts n b'))) hj
      (hred a b _) (hred a' b' _) (fun _ => SigCode) (fun _ => SigCode) _ _ _ _).
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; split; assumption.
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; split; assumption.
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; apply convtm_cSig; assumption.
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; eapply redty_elSig; eassumption.
    - intros n; destruct (codeFam_lifts_wf wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; eapply redty_elSig; eassumption.
    - intros n m; exact (RedTyEq_sig wfΓ (codeKripkeElLifts ha n m)
        (codeKripkeElFamLifts ha hb n m)).
  Qed.

End Codes.
