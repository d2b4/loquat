(** Reducible binary sums of D5: the type and its code, and the
    injections. The eliminator is in
    MLTTTarget.LogicalRelation.Introductions.SumElim.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.Introductions.Id (after LogRel-Coq at
    commit 9ca549d, its IdRed and reflRed), for the sums of
    MLTTTarget.LogicalRelation.Definition.Sum, whose summands' term
    relations are reducible equality at the summands.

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

End Sum.
