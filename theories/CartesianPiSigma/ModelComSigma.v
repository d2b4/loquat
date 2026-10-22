(** Kan composition in the model of [Model.v], the case of Σ types:
    [com] in a Σ type is related at the line's end, given [com_ok] at
    smaller lines.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Theorem 4.19 (p. 23), that
    compositions are computable, through the reduction rule of
    composition in Σ types (Angiuli et al., MSCS 31, 2021, §2.8,
    p. 445), at the points 0 and 1 only. Split from ModelCom.v, with no
    statement changed.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelCom, CartesianPiSigma.Induction,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPiSigma Require Export ModelCom.
From Loquat.CartesianPiSigma Require Import Induction.
Import ListNotations.

(** * Σ types *)

Lemma com_ok_sigma A B A' a a' t t' b b' z z' :
  (forall C, ty_size C < ty_size (TSigma A B) -> com_ok C) ->
  ~ sat dvar a -> com_goal (TSigma A B) A' a a' t t' b b' z z'.
Proof.
  intros IH Ha HL Eaa _ Hb _; assert (Ha' : ~ sat dvar a') by tauto.
  assert (H0 := HL z); destruct A' as [| | A' B' |]; no_mixed H0; clear H0.
  assert (HAB : forall w, teq (ty_dsubst1 (bdim w) A) (ty_dsubst1 (bdim w) A') /\
    forall u u', sty (ty_dsubst1 (bdim w) A) u u' ->
      teq (ty_subst1 u (ty_dsubst1 (bdim w) B)) (ty_subst1 u' (ty_dsubst1 (bdim w) B')))
    by (intros w; apply teq_sigma, HL).
  assert (HBB : forall w u u', sty (ty_dsubst1 (bdim w) A) u u' ->
      teq (ty_subst1 u (ty_dsubst1 (bdim w) B)) (ty_subst1 u' (ty_dsubst1 (bdim w) B))).
  { intros w; apply (family_eq _ _ (ty_dsubst1 (bdim w) B')
      (teq_per _ _ (proj1 (HAB w)))); [intros; apply core_all | apply HAB]. }
  assert (IA : com_ok A) by (apply IH; size_le).
  assert (IB : forall G, com_ok (ty_subst1 G B)) by (intros G; apply IH; size_le).
  assert (LA : lineq A A') by (intros w; apply HAB).
  assert (LAA : lineq A A) by (intros w; apply (teq_refl_l _ _ (proj1 (HAB w)))).
  assert (PA := fun w => teq_per _ _ (proj1 (HAB w))).
  rewrite ty_dsubst1_sigma in Hb |- *; rewrite sty_sigma in Hb.
  destruct Hb as [Hb1 Hb2].
  assert (FX := fun w => IA A' a a' (fst t) (fst t') (fst b) (fst b') z w LA Eaa
    (fun H => False_ind _ (Ha H)) Hb1 (fun H => False_ind _ (Ha H))).
  assert (FXX := fun w => IA A a a (fst t) (fst t) (fst b) (fst b) z w LAA (iff_refl _)
    (fun H => False_ind _ (Ha H)) (sty_refl_l _ _ _ (PA z) Hb1)
    (fun H => False_ind _ (Ha H))).
  split.
  - eapply sty_expand_l; [apply whs1, WH_com_sigma, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_sigma, Ha' |].
    unfold com_sigma; apply sty_sigma; split.
    + eapply sty_expand_l; [apply whs1, WH_fst_beta |].
      eapply sty_expand_r; [apply whs1, WH_fst_beta |]; exact (proj1 (FX z')).
    + intros v Hv; apply (sty_reduce_r _ _ _ _ (whs1 _ _ (WH_fst_beta _ _))) in Hv.
      eapply sty_expand_l; [apply whs1, WH_snd_beta |].
      eapply sty_expand_r; [apply whs1, WH_snd_beta |].
      assert (LC : lineq (ty_subst1 (fill A (bdim z) a (fst t) (fst b)) B)
                     (ty_subst1 (fill A' (bdim z) a' (fst t') (fst b')) B')).
      { intros w; rewrite !line_inst, !fill_dsubst1; apply HAB, FX. }
      destruct (IB _ _ a a' (snd t) (snd t') (snd b) (snd b') z z' LC Eaa) as [Hm _].
      * intros H; contradiction.
      * rewrite line_inst, fill_dsubst1; apply Hb2, (proj2 (FX z)).
      * intros H; contradiction.
      * rewrite line_inst, fill_dsubst1 in Hm.
        apply (teq_sty _ _ _ _ (HBB z' _ _ (proj1 (PA z') _ _ Hv))), Hm.
  - eapply sty_expand_l; [apply whs1, WH_com_sigma, Ha |].
    unfold com_sigma; apply sty_sigma; split.
    + eapply sty_expand_l; [apply whs1, WH_fst_beta |]; exact (proj2 (FX z)).
    + intros v Hv; apply (sty_reduce_r _ _ _ _ (whs1 _ _ (WH_fst_beta _ _))) in Hv.
      eapply sty_expand_l; [apply whs1, WH_snd_beta |].
      assert (LC : lineq (ty_subst1 (fill A (bdim z) a (fst t) (fst b)) B)
                     (ty_subst1 (fill A (bdim z) a (fst t) (fst b)) B)).
      { intros w; rewrite !line_inst, !fill_dsubst1; apply HBB, FXX. }
      destruct (IB _ _ a a (snd t) (snd t) (snd b) (snd b') z z LC (iff_refl _))
        as [_ Hr].
      * intros H; contradiction.
      * rewrite line_inst, fill_dsubst1; apply Hb2, (proj2 (FX z)).
      * intros H; contradiction.
      * rewrite line_inst, fill_dsubst1 in Hr.
        apply (teq_sty _ _ _ _ (HBB z _ _ (proj1 (PA z) _ _ Hv))), Hr.
Qed.
