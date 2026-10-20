(** Reducible codes of D3's universes, dependent products and dependent
    sums: each is a reducible term of [U j] when its parts are.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Universe.v and
    theories/LogicalRelation/InstKripke.v at commit 9ca549d, its
    UnivEq and instKripkeFam, for D3's Tarski codes.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Escape, .Reduction, .Neutral,
    .Conversion, MLTTUniverses.LogicalRelation.Introductions.Universe,
    .Pi, .Sigma.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Escape Reduction
  Neutral Conversion.
From Loquat.MLTTUniverses.LogicalRelation.Introductions Require Import
  Universe Pi Sigma.

Section Codes.
  Context `{GenericTypingProperties}.

  (** ** Universes *)

  Theorem RedTmEq_cU {l Γ j k} :
    [|- Γ] -> k < j -> j < l -> [Γ ||-<l> cU j k : U j].
  Proof.
    intros wfΓ hk hj.
    pose proof (redtmwf_refl (ty_cU wfΓ hk)) as r.
    unshelve eapply (RedTmEq_U_intro
      {| URedTm_te := cU j k; URedTm_red := r; URedTm_code := UCode |}
      {| URedTm_te := cU j k; URedTm_red := r; URedTm_code := UCode |} hj).
    - apply convtm_cU; assumption.
    - eapply RedTyEq_redSubst; [exact (RedTyEq_U wfΓ hk)| |];
        apply redty_elU; assumption.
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
    destruct (codeFam_wf wfΓ ha hb) as [[tya [tya' [caa' [tyb [tyb' cbb']]]]]].
    pose proof (redtmwf_refl (ty_cProd tya tyb)) as r.
    pose proof (redtmwf_refl (ty_cProd tya' tyb')) as r'.
    unshelve eapply (RedTmEq_U_intro
      {| URedTm_te := cProd a b; URedTm_red := r; URedTm_code := ProdCode |}
      {| URedTm_te := cProd a' b'; URedTm_red := r'; URedTm_code := ProdCode |}
      hj).
    - apply convtm_cProd; assumption.
    - eapply RedTyEq_redSubst;
        [|apply (redty_elProd tya tyb)|apply (redty_elProd tya' tyb')].
      exact (RedTyEq_prod wfΓ (codeKripkeEl ha) (codeKripkeElFam hb)).
  Qed.

  Theorem RedTmEq_cSig {l j Γ a a' b b'} :
    [|- Γ] -> j < l ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a⟨ρ⟩ ≅ a'⟨ρ⟩ : U j]) ->
    (forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<j> t ≅ u : (tEl a)⟨ρ⟩] ->
      [Δ ||-<l> b[t .: (ρ >> tRel)] ≅ b'[u .: (ρ >> tRel)] : U j]) ->
    [Γ ||-<l> cSig a b ≅ cSig a' b' : U j].
  Proof.
    intros wfΓ hj ha hb.
    destruct (codeFam_wf wfΓ ha hb) as [[tya [tya' [caa' [tyb [tyb' cbb']]]]]].
    pose proof (redtmwf_refl (ty_cSig tya tyb)) as r.
    pose proof (redtmwf_refl (ty_cSig tya' tyb')) as r'.
    unshelve eapply (RedTmEq_U_intro
      {| URedTm_te := cSig a b; URedTm_red := r; URedTm_code := SigCode |}
      {| URedTm_te := cSig a' b'; URedTm_red := r'; URedTm_code := SigCode |}
      hj).
    - apply convtm_cSig; assumption.
    - eapply RedTyEq_redSubst;
        [|apply (redty_elSig tya tyb)|apply (redty_elSig tya' tyb')].
      exact (RedTyEq_sig wfΓ (codeKripkeEl ha) (codeKripkeElFam hb)).
  Qed.

End Codes.
