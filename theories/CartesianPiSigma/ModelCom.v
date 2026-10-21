(** Kan composition in the model of [Model.v]: [com] of related tubes
    and bases is related at the line's end, and equal to its base when
    it goes from a point to itself, by induction on the size of the
    line.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Theorem 4.19 (p. 23), that
    compositions are computable, proved by induction on the type
    through the reduction rules of composition in Π, Σ and path types;
    here for C1c's Cartesian [com], whose reducts are the right sides
    of the equations of Angiuli et al., MSCS 2021, §§2.8–2.10, at the
    points 0 and 1 only. Over two points a path is its endpoints, so
    [com] in a path type needs no induction, and a cofibration either
    holds, when [com] is its tube, or fails, when the tube plays no
    part.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelPer, CartesianPiSigma.ModelReducts,
    CartesianPiSigma.Induction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPiSigma Require Export ModelPer ModelReducts.
From Loquat.CartesianPiSigma Require Import Induction.
Import ListNotations.

(** * Kan composition *)

(** Two lines equal at both points. *)
Definition lineq (A A' : ty) : Prop :=
  forall z, teq (ty_dsubst1 (bdim z) A) (ty_dsubst1 (bdim z) A').

(** What [com] in the line [A] satisfies: from [z] to [z'], given
    tubes related at each point when the cofibration holds, related
    bases, and the tube equal to the base at [z]; and from [z] to
    itself. *)
Definition com_goal (A A' : ty) (a a' : cof) (t t' b b' : tm) (z z' : bool) :
  Prop :=
  lineq A A' -> (sat dvar a <-> sat dvar a') ->
  (sat dvar a -> forall w,
     sty (ty_dsubst1 (bdim w) A) (tm_dsubst1 (bdim w) t) (tm_dsubst1 (bdim w) t')) ->
  sty (ty_dsubst1 (bdim z) A) b b' ->
  (sat dvar a -> sty (ty_dsubst1 (bdim z) A) (tm_dsubst1 (bdim z) t) b) ->
  sty (ty_dsubst1 (bdim z') A) (com A (bdim z) (bdim z') a t b)
    (com A' (bdim z) (bdim z') a' t' b') /\
  sty (ty_dsubst1 (bdim z) A) (com A (bdim z) (bdim z) a t b) b.

Definition com_ok (A : ty) : Prop :=
  forall A' a a' t t' b b' z z', com_goal A A' a a' t t' b b' z z'.

Lemma whs1 t u : whstep t u -> whsteps t u.
Proof. intros H; eauto using whsteps. Qed.

Lemma com_ok_tube A A' a a' t t' b b' z z' :
  sat dvar a -> com_goal A A' a a' t t' b b' z z'.
Proof.
  intros Ha HL Eaa Ht Hb Hab; split.
  - eapply sty_expand_l; [apply whs1, WH_com_tube, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_tube, Eaa, Ha |].
    apply Ht, Ha.
  - eapply sty_expand_l; [apply whs1, WH_com_tube, Ha |]; apply Hab, Ha.
Qed.

Lemma com_ok_bool A' a a' t t' b b' z z' :
  ~ sat dvar a -> com_goal TBool A' a a' t t' b b' z z'.
Proof.
  intros Ha HL Eaa _ Hb _; assert (Ha' : ~ sat dvar a') by tauto.
  specialize (HL z); destruct A'; no_mixed HL; split.
  - eapply sty_expand_l; [apply whs1, WH_com_bool, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_bool, Ha' |]; exact Hb.
  - eapply sty_expand_l; [apply whs1, WH_com_bool, Ha |].
    exact (sty_refl_l _ _ _ (teq_per _ _ teq_bool) Hb).
Qed.

(** Coercion, from [com_ok]. *)
Lemma coe_ok A A' u u' z w :
  com_ok A -> lineq A A' -> sty (ty_dsubst1 (bdim z) A) u u' ->
  sty (ty_dsubst1 (bdim w) A) (coe A (bdim z) (bdim w) u)
    (coe A' (bdim z) (bdim w) u') /\
  sty (ty_dsubst1 (bdim z) A) (coe A (bdim z) (bdim z) u) u.
Proof.
  intros IH HL Hu.
  apply (IH A' cbot cbot abort abort u u' z w HL (iff_refl _));
    [intros H; contradiction (sat_cbot H) | exact Hu |
     intros H; contradiction (sat_cbot H)].
Qed.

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

Theorem com_ok_all A : com_ok A.
Proof.
  induction A as [A IH] using ty_size_ind.
  intros A' a a' t t' b b' z z'; destruct (sat_dec dvar a) as [Ha | Ha];
    [now apply com_ok_tube |].
  destruct A; auto using com_ok_bool, com_ok_pi, com_ok_sigma, com_ok_path.
Qed.

(** The two halves of [com_ok], for use. *)
Corollary sem_com A A' a a' t t' b b' z z' :
  lineq A A' -> (sat dvar a <-> sat dvar a') ->
  (sat dvar a -> forall w,
     sty (ty_dsubst1 (bdim w) A) (tm_dsubst1 (bdim w) t) (tm_dsubst1 (bdim w) t')) ->
  sty (ty_dsubst1 (bdim z) A) b b' ->
  (sat dvar a -> sty (ty_dsubst1 (bdim z) A) (tm_dsubst1 (bdim z) t) b) ->
  sty (ty_dsubst1 (bdim z') A) (com A (bdim z) (bdim z') a t b)
    (com A' (bdim z) (bdim z') a' t' b').
Proof. intros; apply (com_ok_all A A' a a' t t' b b' z z'); assumption. Qed.

Corollary sem_com_refl A A' a a' t t' b b' z :
  lineq A A' -> (sat dvar a <-> sat dvar a') ->
  (sat dvar a -> forall w,
     sty (ty_dsubst1 (bdim w) A) (tm_dsubst1 (bdim w) t) (tm_dsubst1 (bdim w) t')) ->
  sty (ty_dsubst1 (bdim z) A) b b' ->
  (sat dvar a -> sty (ty_dsubst1 (bdim z) A) (tm_dsubst1 (bdim z) t) b) ->
  sty (ty_dsubst1 (bdim z) A) (com A (bdim z) (bdim z) a t b) b.
Proof. intros; apply (com_ok_all A A' a a' t t' b b' z z); assumption. Qed.

(** * Examples *)

(** Coercion of [true] along [bool], from 0 to 1, is related to
    itself. *)
Example sem_coe_true :
  sty TBool (coe TBool d0 d1 ttrue) (coe TBool d0 d1 ttrue).
Proof.
  exact (sem_com TBool TBool cbot cbot abort abort ttrue ttrue false true
           (fun _ => teq_bool) (iff_refl _) (fun H => False_ind _ (sat_cbot H))
           sty_true (fun H => False_ind _ (sat_cbot H))).
Qed.
