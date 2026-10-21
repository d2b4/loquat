(** Validity of D5's eliminator of binary sums: it maps valid arguments
    to valid results, and its two β rules are valid.

    Source: Written here, in the form of D5's
    MLTTTarget.Validity.Introductions.IdElim and .Bool (after
    LogRel-Coq at commit 9ca549d, its IdElimValid and natElimZeroValid),
    for the reducible eliminator of
    MLTTTarget.LogicalRelation.Introductions.SumElim. As for J's motive
    there, the branches and the motive are moved to the right summands'
    contexts at the level of validity, by the relations those contexts
    share.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Introductions.Sum, .SumElim,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution, .Expansion, MLTTTarget.Validity.Introductions.Sum.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Sum SumElim.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import Sum.

Section SumElim.
  Context `{GenericTypingProperties}.

  (** ** The eliminator *)

  Theorem VTmEq_sumElim {l Γ A A' B B' P P' hl hl' hr hr' s s'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] ->
    [Γ ,, tSum A B ||-v<l> P ≅ P'] ->
    [Γ ,, A ||-v<l> hl ≅ hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, B ||-v<l> hr ≅ hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ||-v<l> s ≅ s' : tSum A B] ->
    [Γ ||-v<l> tSumElim A B P hl hr s ≅ tSumElim A' B' P' hl' hr' s' :
      P[s..]].
  Proof.
    intros hA hB hP hhl hhr hs.
    pose proof (VTyEq_subst1 (VTyEq_refl_l hP)
      (VTmEq_trans hs (VTmEq_sym hs))) as hPs.
    destruct (VTyEq_ctx hP) as [S2 h2].
    destruct (VTmEq_ctx hhl) as [S1 h1].
    destruct (VTmEq_ctx hhr) as [S3 h3].
    destruct hs as [S [h hs]].
    (** The right motive and branches over the right contexts. *)
    pose proof (VCtx_conv_snoc h h h1 (VTyEq_at hA h)) as h1'.
    pose proof (VCtx_conv_snoc h h h3 (VTyEq_at hB h)) as h3'.
    pose proof (VCtx_conv_snoc h h h2 (VTyEq_at (VTyEq_sum hA hB) h)) as h2'.
    pose proof (VTyEq_ctx_conv h2 h2' (VTyEq_refl_l (VTyEq_sym hP))) as hP'.
    pose proof (VTmEq_conv (VTyEq_ctx_conv h1 h1'
      (VTyEq_sym (VTyEq_inlBranch hA hB hP)))
      (VTmEq_ctx_conv h1 h1' (VTmEq_trans (VTmEq_sym hhl) hhl))) as hhl'.
    pose proof (VTmEq_conv (VTyEq_ctx_conv h3 h3'
      (VTyEq_sym (VTyEq_inrBranch hA hB hP)))
      (VTmEq_ctx_conv h3 h3' (VTmEq_trans (VTmEq_sym hhr) hhr))) as hhr'.
    exists S; split; [exact h|]; intros Δ σ σ' hσ.
    split; [exact (VTyEq_at hPs h _ _ _ hσ)|].
    pose proof (VCtx_refl_l h (VCtx_sym h hσ)) as hσ'.
    (** The motives and branches under the substitutions. *)
    destruct (VCtx_up h2 h hσ) as [_ hup2].
    destruct (escape_RedTyEq (VTyEq_at hP h2 _ _ _ hup2)) as [[tyP _ cPP']].
    destruct (VCtx_up h2' h hσ') as [_ hup2'].
    destruct (escape_RedTyEq (VTyEq_at hP' h2' _ _ _ hup2')) as [[tyP' _ _]].
    destruct (VCtx_up h1 h hσ) as [_ hup1].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhl h1 _ _ _ hup1)))
      as [[tyhl _ chl]].
    destruct (VCtx_up h1' h hσ') as [_ hup1'].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhl' h1' _ _ _ hup1')))
      as [[tyhl' _ _]].
    destruct (VCtx_up h3 h hσ) as [_ hup3].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhr h3 _ _ _ hup3)))
      as [[tyhr _ chr]].
    destruct (VCtx_up h3' h hσ') as [_ hup3'].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhr' h3' _ _ _ hup3')))
      as [[tyhr' _ _]].
    rewrite subst_inlBranch in tyhl, tyhl', chl.
    rewrite subst_inrBranch in tyhr, tyhr', chr.
    destruct (hs _ _ _ hσ) as [_ hsσ].
    rewrite singleSubstComm'; cbn.
    apply (RedTmEq_sumElim (VTyEq_at hA h _ _ _ hσ) (VTyEq_at hB h _ _ _ hσ)
      tyP tyP' cPP'); try assumption.
    - intros m m' hm; rewrite 2!up_single_subst.
      exact (VTyEq_at hP h2 _ _ _ (VCtx_scons h2 h hσ hm)).
    - intros a a' ha; rewrite 2!up_single_subst, <- scons_inlBranch.
      exact (proj2 (VTmEq_at hhl h1 _ _ _ (VCtx_scons h1 h hσ ha))).
    - intros b b' hb; rewrite 2!up_single_subst, <- scons_inrBranch.
      exact (proj2 (VTmEq_at hhr h3 _ _ _ (VCtx_scons h3 h hσ hb))).
  Qed.

  (** ** The β rules of the eliminator *)

  (** The typing of the eliminator's motive and branches under a
      substitution. *)
  Lemma VTmEq_sumElim_ty {l Γ A B P hl hr S Δ σ σ'} :
    [Γ ,, tSum A B ||-v<l> P] ->
    [Γ ,, A ||-v<l> hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, B ||-v<l> hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    VCtx Γ S -> S Δ σ σ' ->
    inhabited ([Δ ,, tSum A[σ] B[σ] |- P[up_term_term σ]] ×
      [Δ ,, A[σ] |- hl[up_term_term σ] :
        P[up_term_term σ][tInl A[σ]⟨↑⟩ B[σ]⟨↑⟩ (tRel 0)]⇑] ×
      [Δ ,, B[σ] |- hr[up_term_term σ] :
        P[up_term_term σ][tInr A[σ]⟨↑⟩ B[σ]⟨↑⟩ (tRel 0)]⇑]).
  Proof.
    intros hP hhl hhr h hσ; pose proof (VCtx_refl_l h hσ) as hσσ.
    destruct (VTyEq_ctx hP) as [S2 h2].
    destruct (VTmEq_ctx hhl) as [S1 h1].
    destruct (VTmEq_ctx hhr) as [S3 h3].
    destruct (VCtx_up h2 h hσσ) as [_ hup2].
    destruct (escape_RedTyEq (VTyEq_at hP h2 _ _ _ hup2)) as [[tyP _ _]].
    destruct (VCtx_up h1 h hσσ) as [_ hup1].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhl h1 _ _ _ hup1)))
      as [[tyhl _ _]].
    destruct (VCtx_up h3 h hσσ) as [_ hup3].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhr h3 _ _ _ hup3)))
      as [[tyhr _ _]].
    rewrite subst_inlBranch in tyhl; rewrite subst_inrBranch in tyhr.
    exact (inhabits (tyP, tyhl, tyhr)).
  Qed.

  Theorem VTmEq_sumElim_inl {l Γ A A' B B' P hl hr a} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] ->
    [Γ ,, tSum A B ||-v<l> P] ->
    [Γ ,, A ||-v<l> hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, B ||-v<l> hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ||-v<l> a : A] ->
    [Γ ||-v<l> tSumElim A B P hl hr (tInl A' B' a) ≅ hl[a..] :
      P[(tInl A' B' a)..]].
  Proof.
    intros hA hB hP hhl hhr ha.
    pose proof (VTmEq_subst1 hhl ha) as hla; rewrite single_inlBranch in hla.
    pose proof (VTmEq_conv (VTyEq_subst1 hP (VTmEq_sym (VTmEq_inl hA hB ha)))
      hla) as hla'.
    destruct (VTmEq_ctx ha) as [S h].
    apply (VTmEq_red_l h hla'); intros Δ σ σ' hσ.
    pose proof (VCtx_refl_l h hσ) as hσσ.
    destruct (VTmEq_sumElim_ty hP hhl hhr h hσ) as [[tyP [tyhl tyhr]]].
    destruct (escape_RedTyEq (VTyEq_at hA h _ _ _ hσσ)) as [[tyA tyA' cA]].
    destruct (escape_RedTyEq (VTyEq_at hB h _ _ _ hσσ)) as [[tyB tyB' cB]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at ha h _ _ _ hσ))) as [[tya _ _]].
    rewrite !singleSubstComm'; cbn.
    exact (inhabits (redtm_sumElimInl tyA tyB tyP tyhl tyhr tyA' tyB' cA cB
      tya)).
  Qed.

  Theorem VTmEq_sumElim_inr {l Γ A A' B B' P hl hr b} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] ->
    [Γ ,, tSum A B ||-v<l> P] ->
    [Γ ,, A ||-v<l> hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, B ||-v<l> hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ||-v<l> b : B] ->
    [Γ ||-v<l> tSumElim A B P hl hr (tInr A' B' b) ≅ hr[b..] :
      P[(tInr A' B' b)..]].
  Proof.
    intros hA hB hP hhl hhr hb.
    pose proof (VTmEq_subst1 hhr hb) as hrb; rewrite single_inrBranch in hrb.
    pose proof (VTmEq_conv (VTyEq_subst1 hP (VTmEq_sym (VTmEq_inr hA hB hb)))
      hrb) as hrb'.
    destruct (VTmEq_ctx hb) as [S h].
    apply (VTmEq_red_l h hrb'); intros Δ σ σ' hσ.
    pose proof (VCtx_refl_l h hσ) as hσσ.
    destruct (VTmEq_sumElim_ty hP hhl hhr h hσ) as [[tyP [tyhl tyhr]]].
    destruct (escape_RedTyEq (VTyEq_at hA h _ _ _ hσσ)) as [[tyA tyA' cA]].
    destruct (escape_RedTyEq (VTyEq_at hB h _ _ _ hσσ)) as [[tyB tyB' cB]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hb h _ _ _ hσ))) as [[tyb _ _]].
    rewrite !singleSubstComm'; cbn.
    exact (inhabits (redtm_sumElimInr tyA tyB tyP tyhl tyhr tyA' tyB' cA cB
      tyb)).
  Qed.

End SumElim.
