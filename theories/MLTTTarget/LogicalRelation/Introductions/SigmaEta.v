(** Extensionality of pairs in D5's logical relation: reducible terms of
    a Σ type whose projections are reducibly equal are reducibly equal,
    so the η-expansion of a reducible pair is reducibly equal to it.
    Extensionality is an instance of LibLogRel's LogRelIntroSigExtProp.v,
    and the η-expansion of its LogRelIntroSigmaEtaProp.v.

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
From Loquat.LibLogRel Require LogRelIntroSigmaEtaProp LogRelIntroSigExtProp.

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
      (fun _ _ _ _ h => escape_RedTyEq h) (fun _ _ _ _ _ h => escape_RedTmEq h)
      (fun _ _ _ _ _ h => RedTmEq_refl_l h) (fun _ _ _ _ _ h => RedTmEq_sym h)
      (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h') (fun _ _ _ _ _ _ h h' => RedTmEq_conv h h')
      (fun _ _ _ _ _ ρ w h => RedTyEq_wk ρ w h) (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h)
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
