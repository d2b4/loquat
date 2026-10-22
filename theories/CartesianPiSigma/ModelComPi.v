(** Kan composition in the model of [Model.v], the case of Π types:
    [com] in a Π type is related at the line's end, given [com_ok] at
    smaller lines.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Theorem 4.19 (p. 23), that
    compositions are computable, through the reduction rule of
    composition in Π types (Angiuli et al., MSCS 31, 2021, §2.9,
    p. 446), at the points 0 and 1 only. Split from ModelCom.v, with no
    statement changed.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelCom, CartesianPiSigma.Induction,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPiSigma Require Export ModelCom.
From Loquat.CartesianPiSigma Require Import Induction.
Import ListNotations.

(** * Π types *)

Lemma com_ok_pi A B A' a a' t t' b b' z z' :
  (forall C, ty_size C < ty_size (TPi A B) -> com_ok C) ->
  ~ sat dvar a -> com_goal (TPi A B) A' a a' t t' b b' z z'.
Proof.
  intros IH Ha HL Eaa _ Hb _; assert (Ha' : ~ sat dvar a') by tauto.
  assert (H0 := HL z); destruct A' as [| A' B' | |]; no_mixed H0; clear H0.
  assert (HAB : forall w, teq (ty_dsubst1 (bdim w) A) (ty_dsubst1 (bdim w) A') /\
    forall u u', sty (ty_dsubst1 (bdim w) A) u u' ->
      teq (ty_subst1 u (ty_dsubst1 (bdim w) B)) (ty_subst1 u' (ty_dsubst1 (bdim w) B')))
    by (intros w; apply teq_pi, HL).
  assert (HBB : forall w u u', sty (ty_dsubst1 (bdim w) A) u u' ->
      teq (ty_subst1 u (ty_dsubst1 (bdim w) B)) (ty_subst1 u' (ty_dsubst1 (bdim w) B))).
  { intros w; apply (family_eq _ _ (ty_dsubst1 (bdim w) B')
      (teq_per _ _ (proj1 (HAB w)))); [intros; apply core_all | apply HAB]. }
  assert (IA : com_ok A) by (apply IH; size_le).
  assert (IB : forall G, com_ok (ty_subst1 G B)) by (intros G; apply IH; size_le).
  assert (LA : lineq A A') by (intros w; apply HAB).
  assert (LAA : lineq A A) by (intros w; apply (teq_refl_l _ _ (proj1 (HAB w)))).
  assert (PA := fun w => teq_per _ _ (proj1 (HAB w))).
  assert (Hbb := sty_refl_l _ _ _ (teq_per _ _ (HL z)) Hb).
  rewrite ty_dsubst1_pi in Hb, Hbb |- *; rewrite sty_pi in Hb, Hbb; split.
  - eapply sty_expand_l; [apply whs1, WH_com_pi, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_pi, Ha' |].
    apply sty_pi; intros u u' Hu.
    eapply sty_expand_l; [apply whs1, whstep_com_pi |].
    eapply sty_expand_r; [apply whs1, whstep_com_pi |].
    destruct (coe_ok _ _ _ _ z' z' IA LA Hu) as [_ Hc].
    assert (LC : lineq (ty_subst1 (fill A (bdim z') cbot abort u) B)
                   (ty_subst1 (fill A' (bdim z') cbot abort u') B')).
    { intros w; rewrite !line_inst, !fill_dsubst1.
      apply HAB; exact (proj1 (coe_ok _ _ _ _ z' w IA LA Hu)). }
    destruct (IB _ _ a a' (app t (fill A (bdim z') cbot abort u))
                (app t' (fill A' (bdim z') cbot abort u'))
                (app b (coe A (bdim z') (bdim z) u))
                (app b' (coe A' (bdim z') (bdim z) u'))
                z z' LC Eaa) as [Hm _].
    + intros H; contradiction.
    + rewrite line_inst, fill_dsubst1; apply Hb.
      exact (proj1 (coe_ok _ _ _ _ z' z IA LA Hu)).
    + intros H; contradiction.
    + rewrite line_inst, fill_dsubst1 in Hm.
      apply (teq_sty _ _ _ _ (HBB z' _ _ Hc)), Hm.
  - eapply sty_expand_l; [apply whs1, WH_com_pi, Ha |].
    apply sty_pi; intros u u' Hu.
    eapply sty_expand_l; [apply whs1, whstep_com_pi |].
    destruct (coe_ok _ _ _ _ z z IA LAA (sty_refl_l _ _ _ (PA z) Hu)) as [Hcc Hc].
    assert (LC : lineq (ty_subst1 (fill A (bdim z) cbot abort u) B)
                   (ty_subst1 (fill A (bdim z) cbot abort u) B)).
    { intros w; rewrite !line_inst, !fill_dsubst1.
      apply HBB; exact (proj1 (coe_ok _ _ _ _ z w IA LAA (sty_refl_l _ _ _ (PA z) Hu))). }
    destruct (IB _ _ a a (app t (fill A (bdim z) cbot abort u))
                (app t (fill A (bdim z) cbot abort u))
                (app b (coe A (bdim z) (bdim z) u)) (app b (coe A (bdim z) (bdim z) u))
                z z LC (iff_refl _)) as [_ Hr].
    + intros H; contradiction.
    + rewrite line_inst, fill_dsubst1; apply Hbb, Hcc.
    + intros H; contradiction.
    + rewrite line_inst, fill_dsubst1 in Hr.
      assert (Hy := Hbb _ _ (proj2 (PA z) _ _ _ Hc Hu)).
      apply (teq_sty _ _ _ _ (HBB z _ _ Hc)).
      exact (sty_trans _ _ _ _ _ (HBB z _ _ Hcc) Hr Hy).
Qed.
