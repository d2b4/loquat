(** Reducible binary sums of D5: the type and its code, the
    injections, and the eliminator applied to reducible arguments.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.Introductions.Id and .IdElim (after
    LogRel-Coq at commit 9ca549d, its IdRed, reflRed and IdElimRedEq),
    for the sums of MLTTTarget.LogicalRelation.Definition.Sum, whose
    summands' term relations are reducible equality at the summands.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Symmetry, .Transitivity,
    .Reduction, .Neutral, .Conversion, .Irrelevance, .Inversion,
    MLTTTarget.LogicalRelation.Introductions.Universe.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion Irrelevance Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe.

Section Sum.
  Context `{GenericTypingProperties}.

  (** ** The type *)

  Theorem RedTyEq_sum {l Γ A A' B B'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> B ≅ B'] ->
    [Γ ||-<l> tSum A B ≅ tSum A' B'].
  Proof.
    intros hA hB.
    destruct (escape_RedTyEq hA) as [[wfA wfA' cA]].
    destruct (escape_RedTyEq hB) as [[wfB wfB' cB]].
    unshelve epose (SA := Build_SumRedTy Γ (tSum A B) (tSum A' B')
      A A' B B' _ _ _).
    1,2: apply redtywf_refl, wft_sum; assumption.
    1: apply convty_sum; assumption.
    exists (SumRedTmEq SA (fun t u => [Γ ||-<l> t ≅ u : A])
      (fun t u => [Γ ||-<l> t ≅ u : B])).
    unfold LogRel; eapply (LRSum _ _ SA); cbn;
      [exact (RedTyEq_LogRel hA)|exact (RedTyEq_LogRel hB)
      |apply RelEquiv_refl].
  Qed.

  (** Reducible equality at a sum is that of its cases, at the
      summands' reducible equalities. *)
  Lemma RedTmEq_sum_inv {l Γ A B s s' X Y} (SA : SumRedTy Γ X Y) :
    SumRedTy_lhsL SA = A -> SumRedTy_rhsL SA = B ->
    [Γ ||-<l> s ≅ s' : tSum A B] ->
    SumRedTmEq SA (fun t u => [Γ ||-<l> t ≅ u : A])
      (fun t u => [Γ ||-<l> t ≅ u : B]) s s'.
  Proof.
    intros eA eB [R [h hs]].
    destruct (LogRel_sum_inv h)
      as [SA' [RL [RR [eA' [eB' [hL [hR hE]]]]]]].
    eapply (SumRedTmEq_irrel_impl SA' SA RL _ RR); [congruence..| | |].
    - exact (LogRel_RedTmEq hL).
    - exact (LogRel_RedTmEq hR).
    - exact (proj1 (hE s s') hs).
  Qed.

  Lemma RedTmEq_sum_intro {l Γ A B s s' X Y} (SA : SumRedTy Γ X Y) :
    SumRedTy_lhsL SA = A -> SumRedTy_rhsL SA = B ->
    [Γ ||-<l> tSum A B] ->
    SumRedTmEq SA (fun t u => [Γ ||-<l> t ≅ u : A])
      (fun t u => [Γ ||-<l> t ≅ u : B]) s s' ->
    [Γ ||-<l> s ≅ s' : tSum A B].
  Proof.
    intros eA eB [R h] hs; exists R; split; [exact h|].
    destruct (LogRel_sum_inv h)
      as [SA' [RL [RR [eA' [eB' [hL [hR hE]]]]]]].
    apply (proj2 (hE s s')).
    eapply (SumRedTmEq_irrel_impl SA SA'); [congruence..| | |exact hs].
    - exact (RelEquiv_sym _ _ (LogRel_RedTmEq hL)).
    - exact (RelEquiv_sym _ _ (LogRel_RedTmEq hR)).
  Qed.

  (** ** The code *)

  Theorem RedTmEq_cSum {l Γ j a a' b b'} :
    j < l -> [Γ ||-<l> a ≅ a' : U j] -> [Γ ||-<l> b ≅ b' : U j] ->
    [Γ ||-<l> cSum a b ≅ cSum a' b' : U j].
  Proof.
    intros hj haa' hbb'.
    destruct (escape_RedTmEq haa') as [[tya tya' _]].
    destruct (escape_RedTmEq hbb') as [[tyb tyb' _]].
    assert (hred : forall a0 b0, [Γ |- a0 : U j] -> [Γ |- b0 : U j] ->
      forall n, inhabited ([Γ |- lifts n (cSum a0 b0) :⤳*:
        cSum (lifts n a0) (lifts n b0) : U (n + j)])).
    { intros a0 b0 tya0 tyb0.
      apply (redtmwf_lifts (fun n => cSum (lifts n a0) (lifts n b0))).
      - exact (inhabits (redtmwf_refl (ty_cSum tya0 tyb0))).
      - intros n; exact (inhabits
          (ty_cSum (ty_lifts n tya0) (ty_lifts n tyb0))).
      - intros n; exact (inhabits
          (redtm_liftSum (ty_lifts n tya0) (ty_lifts n tyb0))). }
    refine (RedTmEq_U_intro_red _ _
      (fun n => tSum (tEl (lifts n a)) (tEl (lifts n b)))
      (fun n => tSum (tEl (lifts n a')) (tEl (lifts n b'))) hj
      (hred a b tya tyb) (hred a' b' tya' tyb')
      (fun _ => SumCode) (fun _ => SumCode) _ _ _ _).
    - intros n; destruct (RedTmEq_U_conv_lifts n haa') as [ca],
        (RedTmEq_U_conv_lifts n hbb') as [cb].
      exact (inhabits (convtm_cSum ca cb)).
    - intros n; exact (inhabits
        (redty_elSum (ty_lifts n tya) (ty_lifts n tyb))).
    - intros n; exact (inhabits
        (redty_elSum (ty_lifts n tya') (ty_lifts n tyb'))).
    - intros n m; exact (RedTyEq_sum (RedTmEq_U_El_lifts n m haa')
        (RedTmEq_U_El_lifts n m hbb')).
  Qed.

  (** ** The injections *)

  (** Two injections on the left, of related terms, with summands
      convertible to those of the sum. *)
  Theorem RedTmEq_inl_gen {l Γ A B A0 A1 B0 B1 a a'} :
    [Γ ||-<l> tSum A B] ->
    [Γ |- A0] -> [Γ |- A1] -> [Γ |- B0] -> [Γ |- B1] ->
    [Γ |- A ≅ A0] -> [Γ |- A ≅ A1] -> [Γ |- B ≅ B0] -> [Γ |- B ≅ B1] ->
    [Γ ||-<l> a ≅ a' : A] ->
    [Γ ||-<l> tInl A0 B0 a ≅ tInl A1 B1 a' : tSum A B].
  Proof.
    intros hS wfA0 wfA1 wfB0 wfB1 cA0 cA1 cB0 cB1 ha.
    destruct (escape_RedTmEq ha) as [[tya tya' caa']].
    pose proof hS as [R h].
    destruct (LogRel_sum_inv h) as [SA [RL [RR [eA [eB _]]]]].
    assert (eO : SumRedTy_outTy SA = tSum A B)
      by (unfold SumRedTy_outTy; congruence).
    apply (RedTmEq_sum_intro SA eA eB hS).
    assert (ty : forall A2 B2 z, [Γ |- A2] -> [Γ |- B2] ->
      [Γ |- A ≅ A2] -> [Γ |- B ≅ B2] -> [Γ |- z : A] ->
      [Γ |- tInl A2 B2 z : tSum A B]).
    { intros A2 B2 z wfA2 wfB2 cA2 cB2 tyz.
      eapply ty_conv; [apply ty_inl; [exact wfA2|exact wfB2|]|].
      - eapply ty_conv; [exact tyz|exact cA2].
      - apply convty_sum; symmetry; assumption. }
    exists (tInl A0 B0 a) (tInl A1 B1 a'); rewrite ?eO.
    - apply redtmwf_refl, ty; assumption.
    - apply redtmwf_refl, ty; assumption.
    - eapply convtm_conv;
        [apply convtm_inl; [exact wfA0|exact wfB0| | |]|].
      + etransitivity; [symmetry|]; eassumption.
      + etransitivity; [symmetry|]; eassumption.
      + eapply convtm_conv; [exact caa'|exact cA0].
      + apply convty_sum; symmetry; assumption.
    - apply inlReq; rewrite ?eA, ?eB; assumption.
  Qed.

  Theorem RedTmEq_inr_gen {l Γ A B A0 A1 B0 B1 b b'} :
    [Γ ||-<l> tSum A B] ->
    [Γ |- A0] -> [Γ |- A1] -> [Γ |- B0] -> [Γ |- B1] ->
    [Γ |- A ≅ A0] -> [Γ |- A ≅ A1] -> [Γ |- B ≅ B0] -> [Γ |- B ≅ B1] ->
    [Γ ||-<l> b ≅ b' : B] ->
    [Γ ||-<l> tInr A0 B0 b ≅ tInr A1 B1 b' : tSum A B].
  Proof.
    intros hS wfA0 wfA1 wfB0 wfB1 cA0 cA1 cB0 cB1 hb.
    destruct (escape_RedTmEq hb) as [[tyb tyb' cbb']].
    pose proof hS as [R h].
    destruct (LogRel_sum_inv h) as [SA [RL [RR [eA [eB _]]]]].
    assert (eO : SumRedTy_outTy SA = tSum A B)
      by (unfold SumRedTy_outTy; congruence).
    apply (RedTmEq_sum_intro SA eA eB hS).
    assert (ty : forall A2 B2 z, [Γ |- A2] -> [Γ |- B2] ->
      [Γ |- A ≅ A2] -> [Γ |- B ≅ B2] -> [Γ |- z : B] ->
      [Γ |- tInr A2 B2 z : tSum A B]).
    { intros A2 B2 z wfA2 wfB2 cA2 cB2 tyz.
      eapply ty_conv; [apply ty_inr; [exact wfA2|exact wfB2|]|].
      - eapply ty_conv; [exact tyz|exact cB2].
      - apply convty_sum; symmetry; assumption. }
    exists (tInr A0 B0 b) (tInr A1 B1 b'); rewrite ?eO.
    - apply redtmwf_refl, ty; assumption.
    - apply redtmwf_refl, ty; assumption.
    - eapply convtm_conv;
        [apply convtm_inr; [exact wfA0|exact wfB0| | |]|].
      + etransitivity; [symmetry|]; eassumption.
      + etransitivity; [symmetry|]; eassumption.
      + eapply convtm_conv; [exact cbb'|exact cB0].
      + apply convty_sum; symmetry; assumption.
    - apply inrReq; rewrite ?eA, ?eB; assumption.
  Qed.

  Theorem RedTmEq_inl {l Γ A A' B B' a a'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> B ≅ B'] -> [Γ ||-<l> a ≅ a' : A] ->
    [Γ ||-<l> tInl A B a ≅ tInl A' B' a' : tSum A B].
  Proof.
    intros hA hB ha.
    destruct (escape_RedTyEq hA) as [[wfA wfA' cA]].
    destruct (escape_RedTyEq hB) as [[wfB wfB' cB]].
    apply RedTmEq_inl_gen; try assumption;
      [exact (RedTyEq_sum (RedTyEq_refl_l hA) (RedTyEq_refl_l hB))
      |exact (lrefl cA)|exact (lrefl cB)].
  Qed.

  Theorem RedTmEq_inr {l Γ A A' B B' b b'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> B ≅ B'] -> [Γ ||-<l> b ≅ b' : B] ->
    [Γ ||-<l> tInr A B b ≅ tInr A' B' b' : tSum A B].
  Proof.
    intros hA hB hb.
    destruct (escape_RedTyEq hA) as [[wfA wfA' cA]].
    destruct (escape_RedTyEq hB) as [[wfB wfB' cB]].
    apply RedTmEq_inr_gen; try assumption;
      [exact (RedTyEq_sum (RedTyEq_refl_l hA) (RedTyEq_refl_l hB))
      |exact (lrefl cA)|exact (lrefl cB)].
  Qed.

  (** ** The eliminator *)

  (** The branches are open terms, so their reducibility is assumed at
      every reducible instance of their variable. *)
  Theorem RedTmEq_sumElim {l Γ A A' B B' P P' hl hl' hr hr' s s'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> B ≅ B'] ->
    [Γ ,, tSum A B |- P] -> [Γ ,, tSum A' B' |- P'] ->
    [Γ ,, tSum A B |- P ≅ P'] ->
    (forall m m', [Γ ||-<l> m ≅ m' : tSum A B] ->
      [Γ ||-<l> P[m..] ≅ P'[m'..]]) ->
    [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, A' |- hl' : P'[tInl A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, A |- hl ≅ hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    (forall a a', [Γ ||-<l> a ≅ a' : A] ->
      [Γ ||-<l> hl[a..] ≅ hl'[a'..] : P[(tInl A B a)..]]) ->
    [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, B' |- hr' : P'[tInr A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑] ->
    [Γ ,, B |- hr ≅ hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
    (forall b b', [Γ ||-<l> b ≅ b' : B] ->
      [Γ ||-<l> hr[b..] ≅ hr'[b'..] : P[(tInr A B b)..]]) ->
    [Γ ||-<l> s ≅ s' : tSum A B] ->
    [Γ ||-<l> tSumElim A B P hl hr s ≅ tSumElim A' B' P' hl' hr' s' :
      P[s..]].
  Proof.
    intros hA hB tyP tyP' cPP' hPQ tyhl tyhl' chl hhl tyhr tyhr' chr hhr
      hss'.
    assert (hPP : forall m m', [Γ ||-<l> m ≅ m' : tSum A B] ->
      [Γ ||-<l> P[m..] ≅ P[m'..]]).
    { intros m m' hm; exact (RedTyEq_trans (hPQ _ _ hm)
        (RedTyEq_sym (hPQ _ _ (RedTmEq_refl_l (RedTmEq_sym hm))))). }
    pose proof (RedTyEq_sum (RedTyEq_refl_l hA) (RedTyEq_refl_l hB)) as hS.
    destruct (escape_RedTyEq hA) as [[wfA wfA' cA]].
    destruct (escape_RedTyEq hB) as [[wfB wfB' cB]].
    pose proof (convty_sum cA cB) as cS.
    (** The weak-head normal forms of [s] and [s']. *)
    pose proof hss' as [R [h _]].
    destruct (LogRel_sum_inv h) as [SA [RL [RR [eA [eB _]]]]].
    pose proof (RedTmEq_sum_inv SA eA eB hss')
      as [nfL nfR redL redR cnf prop].
    assert (eO : SumRedTy_outTy SA = tSum A B)
      by (unfold SumRedTy_outTy; congruence).
    rewrite eO in redL, redR, cnf.
    assert (hnf : [Γ ||-<l> nfL ≅ nfR : tSum A B]).
    { apply (RedTmEq_sum_intro SA eA eB hS).
      exists nfL nfR; try rewrite eO; [| | |exact prop].
      - apply redtmwf_refl, (tmr_wf_r redL).
      - apply redtmwf_refl, (tmr_wf_r redR).
      - exact cnf. }
    assert (hsnf : [Γ ||-<l> s ≅ nfL : tSum A B]).
    { eapply RedTmEq_trans; [|exact (RedTmEq_sym hnf)].
      eapply RedTmEq_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
      apply redtm_refl, (tmr_wf_r redR). }
    clear cnf.
    destruct (escape_RedTyEq (hPQ _ _ hss')) as [[_ _ cPs]].
    destruct (escape_RedTyEq (hPQ _ _ hnf)) as [[_ _ cPnf]].
    (** It suffices to relate the eliminations of the normal forms. *)
    enough (hcore : [Γ ||-<l> tSumElim A B P hl hr nfL ≅
      tSumElim A' B' P' hl' hr' nfR : P[nfL..]]).
    { eapply RedTmEq_redSubst.
      - eapply RedTmEq_conv; [exact (hPP _ _ hsnf)|exact hcore].
      - eapply redtm_sumElim; try eassumption; exact (tmr_wf_red redL).
      - eapply redtm_conv;
          [eapply redtm_sumElim; try eassumption|symmetry; exact cPs].
        eapply redtm_conv; [exact (tmr_wf_red redR)|exact cS]. }
    clear hss' hsnf cPs.
    destruct prop as [A0 A1 B0 B1 a a' wfA0 wfA1 wfB0 wfB1 cA0 cA1 cB0 cB1 ha
      |A0 A1 B0 B1 b b' wfA0 wfA1 wfB0 wfB1 cA0 cA1 cB0 cB1 hb
      |n n' tyn tyn' cnn'].
    (** Injections: both eliminations reduce to the branches. *)
    - rewrite ?eA, ?eB in *; cbn in ha.
      destruct (escape_RedTmEq ha) as [[tya tya' _]].
      pose proof (RedTmEq_inl_gen hS wfA wfA0 wfB wfB0 (lrefl cA)
        cA0 (lrefl cB) cB0 (RedTmEq_refl_l ha)) as hin.
      pose proof (RedTmEq_conv (hPP _ _ (RedTmEq_sym hin))
        (hhl _ _ ha)) as hhl0.
      eapply RedTmEq_redSubst; [exact hhl0| |].
      + eapply redtm_sumElimInl; eassumption.
      + eapply redtm_conv; [eapply redtm_sumElimInl; try eassumption|].
        * etransitivity; [symmetry|]; eassumption.
        * etransitivity; [symmetry|]; eassumption.
        * eapply ty_conv; eassumption.
        * symmetry; exact cPnf.
    - rewrite ?eA, ?eB in *; cbn in hb.
      destruct (escape_RedTmEq hb) as [[tyb tyb' _]].
      pose proof (RedTmEq_inr_gen hS wfA wfA0 wfB wfB0 (lrefl cA)
        cA0 (lrefl cB) cB0 (RedTmEq_refl_l hb)) as hin.
      pose proof (RedTmEq_conv (hPP _ _ (RedTmEq_sym hin))
        (hhr _ _ hb)) as hhr0.
      eapply RedTmEq_redSubst; [exact hhr0| |].
      + eapply redtm_sumElimInr; eassumption.
      + eapply redtm_conv; [eapply redtm_sumElimInr; try eassumption|].
        * etransitivity; [symmetry|]; eassumption.
        * etransitivity; [symmetry|]; eassumption.
        * eapply ty_conv; eassumption.
        * symmetry; exact cPnf.
    (** Neutral normal forms: the eliminations are neutral. *)
    - rewrite eO in tyn, tyn', cnn'.
      apply RedTmEq_neu; [exact (RedTyEq_refl_l (hPP _ _ hnf))
        |reflexivity|reflexivity| | | ].
      + eapply ty_sumElim; eassumption.
      + eapply ty_conv; [eapply ty_sumElim; try eassumption|].
        * eapply ty_conv; eassumption.
        * symmetry; exact cPnf.
      + eapply convneu_sumElim; eassumption.
  Qed.

End Sum.
