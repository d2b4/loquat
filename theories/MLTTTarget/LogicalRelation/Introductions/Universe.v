(** Reducible universes of D5: the universe [U j] is reducible at every
    level above [j], reducibly equal codes of [U j] have reducibly
    convertible decodings at level [j], and codes with reducibly
    convertible decodings are reducibly equal.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Universe.v at commit 9ca549d,
    its redUOne and UnivEq, with Tarski universes at every level in
    place of one Russell universe.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Universe,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Inversion, .Reduction.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Inversion
  Reduction.

Section Universe.
  Context `{GenericTypingProperties}.

  (** ** The universes *)

  Theorem RedTyEq_U {l Γ j} : [|- Γ] -> j < l -> [Γ ||-<l> U j].
  Proof.
    intros wfΓ hj.
    pose (hU := {| URedTy_level := j; URedTy_lt := hj;
      URedTy_redL := redtywf_refl (wft_U wfΓ);
      URedTy_redR := redtywf_refl (wft_U wfΓ) |} : URedTy l Γ (U j) (U j)).
    exists (URedTmEq (LogRelBelow l j) j Γ); exact (LRU hU (RelEquiv_refl _)).
  Qed.

  (** ** Codes *)

  (** Reducibly equal codes have reducibly convertible decodings, at the
      level of their universe, after any number of lifts on each side,
      and their lifts reduce to convertible codes. *)
  Theorem RedTmEq_U_El_lifts {l Γ j a b} n m :
    [Γ ||-<l> a ≅ b : U j] -> [Γ ||-<j> tEl (lifts n a) ≅ tEl (lifts m b)].
  Proof.
    intros [R [h hab]]; destruct (LogRel_U_inv h) as [_ hE].
    apply hE in hab; destruct hab as [_ hrel]; exact (hrel n m).
  Qed.

  Theorem RedTmEq_U_El {l Γ j a b} :
    [Γ ||-<l> a ≅ b : U j] -> [Γ ||-<j> tEl a ≅ tEl b].
  Proof. exact (RedTmEq_U_El_lifts 0 0). Qed.

  Theorem RedTmEq_U_code {l Γ j a b} n :
    [Γ ||-<l> a ≅ b : U j] -> UCodeEq (n + j) Γ (lifts n a) (lifts n b).
  Proof.
    intros [R [h hab]]; destruct (LogRel_U_inv h) as [_ hE].
    apply hE in hab; destruct hab as [hcode _]; exact (hcode n).
  Qed.

  (** Terms that reduce to convertible codes are convertible, so the
      lifts of reducibly equal codes are. *)
  Lemma UCodeEq_conv {j Γ t u} :
    UCodeEq j Γ t u -> inhabited ([Γ |- t ≅ u : U j]).
  Proof.
    intros [[te rt ct] [ue ru cu] e]; cbn in e; constructor.
    pose proof (wfc_ty (tmr_wf_r rt)) as wfΓ.
    eapply convtm_exp; [exact (tmr_wf_red rt)|exact (tmr_wf_red ru)
      |exact (wft_U wfΓ)|exact (tmr_wf_r rt)|exact (tmr_wf_r ru)
      |exact (convty_uni wfΓ)|exact e].
  Qed.

  Theorem RedTmEq_U_conv_lifts {l Γ j a b} n :
    [Γ ||-<l> a ≅ b : U j] ->
    inhabited ([Γ |- lifts n a ≅ lifts n b : U (n + j)]).
  Proof. intros h; exact (UCodeEq_conv (RedTmEq_U_code n h)). Qed.

  (** Codes whose lifts reduce to convertible codes, with reducibly
      convertible decodings after any lifts, are reducibly equal. *)
  Theorem RedTmEq_U_intro {l Γ j a b} :
    j < l ->
    (forall n, UCodeEq (n + j) Γ (lifts n a) (lifts n b)) ->
    (forall n m, [Γ ||-<j> tEl (lifts n a) ≅ tEl (lifts m b)]) ->
    [Γ ||-<l> a ≅ b : U j].
  Proof.
    intros hj hc hEl.
    destruct (escape_RedTyEq (hEl 0 0)) as [[tyA _ _]].
    destruct (RedTyEq_U (wfc_wft tyA) hj) as [R h].
    exists R; split; [exact h|].
    apply (proj2 (LogRel_U_inv h)).
    exact (Build_URedTmEq _ _ _ _ _ hc hEl).
  Qed.

  (** The same, from the reductions of the lifts to codes [cL n] and
      [cR n], and of the decodings of those codes to reducibly
      convertible types. *)
  Theorem RedTmEq_U_intro_red {l Γ j a b} (cL cR TL TR : nat -> term) :
    j < l ->
    (forall n, inhabited ([Γ |- lifts n a :⤳*: cL n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- lifts n b :⤳*: cR n : U (n + j)])) ->
    (forall n, isCode (cL n)) -> (forall n, isCode (cR n)) ->
    (forall n, inhabited ([Γ |- cL n ≅ cR n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- tEl (cL n) ⤳* TL n])) ->
    (forall n, inhabited ([Γ |- tEl (cR n) ⤳* TR n])) ->
    (forall n m, [Γ ||-<j> TL n ≅ TR m]) ->
    [Γ ||-<l> a ≅ b : U j].
  Proof.
    intros hj ra rb ca cb hc hTL hTR hT; apply (RedTmEq_U_intro hj).
    - intros n; destruct (ra n) as [ran], (rb n) as [rbn], (hc n) as [hcn].
      exact (Build_UCodeEq _ _ _ _
        {| URedTm_te := cL n; URedTm_red := ran; URedTm_code := ca n |}
        {| URedTm_te := cR n; URedTm_red := rbn; URedTm_code := cb n |} hcn).
    - intros n m; destruct (ra n) as [ran], (rb m) as [rbm],
        (hTL n) as [hl], (hTR m) as [hr].
      eapply RedTyEq_redSubst; [exact (hT n m)| |].
      + etransitivity; [exact (redty_el (tmr_wf_red ran))|exact hl].
      + etransitivity; [exact (redty_el (tmr_wf_red rbm))|exact hr].
  Qed.

End Universe.
