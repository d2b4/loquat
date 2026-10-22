(** Kan composition in the model of [Model.v], the case of path types:
    [com] in a path type is related at the line's end. Over two points
    a path is its endpoints, so the case needs no induction.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Theorem 4.19 (p. 23), that
    compositions are computable, through the reduction rule of
    composition in path types (Angiuli et al., MSCS 31, 2021, §2.10,
    p. 447), at the points 0 and 1 only. Split from ModelCom.v, with no
    statement changed.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelCom, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPiSigma Require Export ModelCom.
Import ListNotations.

(** * Path types *)

Lemma com_ok_path A e0 e1 A' a a' t t' b b' z z' :
  ~ sat dvar a -> com_goal (TPath A e0 e1) A' a a' t t' b b' z z'.
Proof.
  intros Ha HL Eaa _ Hb _; assert (Ha' : ~ sat dvar a') by tauto.
  assert (H0 := HL z); destruct A' as [| | | A' e0' e1']; no_mixed H0; clear H0.
  assert (HP : forall w, teq (TPath (ty_dsubst (dup (dscons (bdim w) dvar)) A)
      (tm_dsubst1 (bdim w) e0) (tm_dsubst1 (bdim w) e1))
      (TPath (ty_dsubst (dup (dscons (bdim w) dvar)) A')
      (tm_dsubst1 (bdim w) e0') (tm_dsubst1 (bdim w) e1')))
    by (intros w; rewrite <- !ty_dsubst1_path; apply HL).
  assert (E := fun w => proj1 (teq_path _ _ _ _ _ _) (HP w)).
  assert (P0 := fun w => teq_per _ _ (proj1 (E w) false)).
  assert (P1 := fun w => teq_per _ _ (proj1 (E w) true)).
  rewrite ty_dsubst1_path in Hb |- *; rewrite sty_path in Hb.
  split.
  - eapply sty_expand_l; [apply whs1, WH_com_path, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_path, Ha' |].
    destruct (E z') as (_ & H0 & H1).
    apply sty_path; repeat split; (eapply sty_expand_l;
      [first [apply whsteps_com_path0 | apply whsteps_com_path1]; assumption |]).
    + exact (sty_refl_l _ _ _ (P0 z') H0).
    + exact (proj1 (P0 z') _ _ H0).
    + exact (sty_refl_l _ _ _ (P1 z') H1).
    + exact (proj1 (P1 z') _ _ H1).
  - eapply sty_expand_l; [apply whs1, WH_com_path, Ha |].
    destruct (E z) as (_ & H0 & H1); destruct Hb as (B1 & _ & B3 & _).
    apply sty_path; repeat split; try assumption; (eapply sty_expand_l;
      [first [apply whsteps_com_path0 | apply whsteps_com_path1]; assumption |]).
    + exact (sty_refl_l _ _ _ (P0 z) H0).
    + exact (sty_refl_l _ _ _ (P1 z) H1).
Qed.
