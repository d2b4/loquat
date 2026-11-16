(** Reducible Σ types of D5: the Σ type of a reducible domain and
    codomain family, its domain and codomains, and the projections of
    reducibly equal pairs: instances of LibLogRel's
    LogRelIntroParamProp.v and LogRelIntroParamElimProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Poly.v and Sigma.v at commit
    9ca549d: mkParamRedTy for Σ, fstRed and sndRed.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Sigma,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Symmetry Transitivity Reduction Inversion Conversion Neutral.
From Loquat.LibLogRel Require LogRelIntroParamProp LogRelIntroParamElimProp.

Section Sigma.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_sym := (fun _ _ _ _ _ h => LogRel_sym h).
  Local Notation h_trans := (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h').
  Local Notation h_esc := (fun _ _ _ _ _ h => escape h).
  Local Notation h_inv := (fun _ _ _ _ _ _ h => LogRel_sig_inv h).
  Local Notation h_redsubst :=
    (fun _ _ _ _ _ _ _ _ _ h h' r r' => LogRel_redSubstTmEq h h' r r').

  (** A Σ type reduces only to itself. *)
  Lemma sig_red_inj {Γ F G F' G'} :
    [Γ |- tSig F G :⤳*: tSig F' G'] -> F = F' /\ G = G'.
  Proof. intros r; injection (redtywf_whnf r whnf_tSig); split; assumption. Qed.

  (** ** Σ types *)

  Theorem RedTyEq_sig {l Γ F F' G G'} :
    [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> F⟨ρ⟩ ≅ F'⟨ρ⟩]) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> G[a .: (ρ >> tRel)] ≅ G'[b .: (ρ >> tRel)]]) ->
    [Γ ||-<l> tSig F G ≅ tSig F' G'].
  Proof.
    exact (LogRelIntroParamProp.RedTyEq_param_prop LogRel h_sym h_trans h_esc
      (fun _ _ _ _ h c t => RedTmEq_var0 h c t) (fun _ _ _ _ h => RedTyEq_LogRel h)
      tSig (fun _ _ _ ΣA RA RB => SigRedTmEq ΣA RA RB)
      (fun l _ _ _ _ ΣA RA RB hd hc he => LRSig l (LogRelBelow l) ΣA RA RB hd hc he)
      (fun _ _ _ h h' => wft_sig h h') (fun _ _ _ _ _ h c c' => convty_sig h c c')
      (fun _ _ h => redtywf_refl h)).
  Qed.

  (** ** Domain and codomain *)

  Theorem RedTyEq_sig_dom {l Γ F F' G G'} :
    [Γ ||-<l> tSig F G ≅ tSig F' G'] -> [Γ ||-<l> F ≅ F'].
  Proof.
    exact (LogRelIntroParamProp.param_dom_prop LogRel tSig
      (fun _ _ _ ΣA RA RB => SigRedTmEq ΣA RA RB) h_inv
      (fun _ _ _ _ _ r => sig_red_inj r)).
  Qed.

  Theorem RedTyEq_sig_cod {l Γ F F' G G' u u'} :
    [Γ ||-<l> tSig F G ≅ tSig F' G'] -> [Γ ||-<l> u ≅ u' : F] ->
    [Γ ||-<l> G[u..] ≅ G'[u'..]].
  Proof.
    exact (LogRelIntroParamProp.param_cod_prop LogRel
      (fun _ _ _ _ _ h => escape_RedTmEq h)
      (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel_tm h h') tSig
      (fun _ _ _ ΣA RA RB => SigRedTmEq ΣA RA RB) h_inv
      (fun _ _ _ _ _ r => sig_red_inj r)).
  Qed.

  (** ** Projections *)

  Theorem RedTmEq_fst {l Γ F G p p'} :
    [Γ ||-<l> p ≅ p' : tSig F G] -> [Γ ||-<l> tFst p ≅ tFst p' : F].
  Proof.
    exact (LogRelIntroParamElimProp.RedTmEq_fst_prop (Pair := tPair) (Snd := tSnd)
      LogRel h_redsubst h_inv (fun _ _ _ _ _ r => sig_red_inj r)
      (fun _ _ _ _ _ r => redtm_fst r)).
  Qed.

  Theorem RedTmEq_snd {l Γ F G p p'} :
    [Γ ||-<l> p ≅ p' : tSig F G] ->
    [Γ ||-<l> tSnd p ≅ tSnd p' : G[(tFst p)..]].
  Proof.
    exact (LogRelIntroParamElimProp.RedTmEq_snd_prop (Pair := tPair) LogRel h_sym
      h_trans h_esc (fun _ _ _ _ _ _ h h' => LogRel_tm_sym h h')
      (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h')
      (fun _ _ _ _ _ _ _ _ h h' r => LogRel_redSubstTm h h' r) h_redsubst h_inv
      (fun _ _ _ _ _ r => sig_red_inj r) (fun _ _ _ _ _ r => redtm_fst r)
      (fun _ _ _ _ _ r => redtm_snd r) (fun _ _ _ _ _ r c => redtm_conv r c)).
  Qed.

End Sigma.
