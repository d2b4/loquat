(** Kan composition in C2's model (Model.v), third part: the case of
    Σ types, given [com_ok] at smaller lines, with the right line
    without a face.

    Source: Written here, following C1c's ModelComSigma.v (CartesianPiSigma),
    whose [com_ok_sigma] this restates over any dimensions, and through
    it Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    §4, Theorem 4.19 (p. 23), through the reduction rule of composition
    in Σ types (Angiuli et al., MSCS 31, 2021, §2.8, p. 445, which C2's
    [com_sigma] follows). Departures from C1c's: the dimensions are
    any, so a tube's cofibration may hold after a substitution though
    not before, where the filling of the first components is their
    tube ([whsteps_fill_tube]); and the second components' line, filled
    from the first's, is related with the line's variable free by
    [fill_com_ksty], filling with any tubes.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.ModelCom, CartesianGlue.Induction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export ModelCom.
From Loquat.CartesianGlue Require Import Induction.
Import ListNotations.

(** * What [com] asks, read on either side *)

Lemma com_pre_refl_l A A' a a' t t' b b' r :
  com_pre A A' a a' t t' b b' r -> com_pre A A a a t t b b' r.
Proof.
  intros (HL & Ea & Ht & Hb & Hab).
  split; [exact (kteq_refl_l _ _ HL) | split; [intros; reflexivity | split; [| split; assumption]]].
  intros tau w H; exact (sty_refl_l _ _ _ (teq_per _ _ (HL (dscons w tau))) (Ht tau w H)).
Qed.

(** * Filling *)

Lemma tm_dsubst_dscons_fill w tau A r a t b :
  tm_dsubst (dscons w tau) (fill A r a t b)
  = com (ty_dsubst (dup tau) A) (dsubst tau r) w (csubst tau a)
      (tm_dsubst (dup tau) t) (tm_dsubst tau b).
Proof.
  rewrite <- fill_dsubst1, <- tm_dsubst_fill; unfold tm_dsubst1; rewrite tm_dsubst_comp.
  apply tm_dsubst_ext; intros [|n]; cbn; [reflexivity | symmetry; apply dsubst_shift_dim].
Qed.

(** Filling where the tube's cofibration holds is the tube. *)
Lemma whsteps_fill_tube w tau A r a t b :
  sat dvar (csubst tau a) ->
  whsteps (tm_dsubst (dscons w tau) (fill A r a t b)) (tm_dsubst (dscons w tau) t).
Proof.
  intros H; rewrite tm_dsubst_dscons_fill; apply whs1.
  replace (tm_dsubst (dscons w tau) t) with (tm_dsubst1 w (tm_dsubst (dup tau) t))
    by (unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext;
        intros n; rewrite dup_dscons; destruct n; cbn; [reflexivity | apply dsubst_id]).
  apply WH_com_tube, H.
Qed.

(** Filling, with any tubes, relates with the line's variable free. *)
Lemma fill_com_ksty A A' a a' t t' b b' r :
  (forall rho, com_ok (ty_dsubst (dup rho) A)) -> com_pre A A' a a' t t' b b' r ->
  ksty A (fill A r a t b) (fill A' r a' t' b').
Proof.
  intros IC H.
  assert (IC' : forall rho, com_ok (ty_dsubst (dup rho) (ty_dsubst (dup dshift) A))).
  { intros rho; rewrite ty_dsubst_comp.
    rewrite (ty_dsubst_ext _ _ (dup (fun n => rho (S n)))) by (intros [|n]; reflexivity).
    apply IC. }
  destruct (com_ksty _ _ _ _ _ _ _ _ _ (dvar 0) IC' (com_pre_dsubst dshift _ _ _ _ _ _ _ _ _ H))
    as [H' _].
  rewrite ty_dsubst1_dup, ty_dsubst_dscons_shift in H'; exact H'.
Qed.

(** * Σ types *)

Lemma com_ok_sigma A B A' a a' t t' b b' r r' :
  (forall C, ty_msize C < ty_msize (TSigma A B) -> com_ok C) ->
  face A' = None -> ~ sat dvar a -> com_goal (TSigma A B) A' a a' t t' b b' r r'.
Proof.
  intros IH EA' Ha H; pose proof H as (HL & Ea & Ht & Hb & Hab).
  assert (Ha' : ~ sat dvar a') by (rewrite <- (csubst_id a'), <- Ea, csubst_id; exact Ha).
  assert (H0 := kteq_teq _ _ HL); destruct A' as [| | A' B' | |]; no_mixed H0; clear H0.
  assert (HAB : forall sigma, teq (ty_dsubst sigma A) (ty_dsubst sigma A') /\
    forall u u', sty (ty_dsubst sigma A) u u' ->
      teq (ty_subst1 u (ty_dsubst sigma B)) (ty_subst1 u' (ty_dsubst sigma B')))
    by (intros sigma; apply teq_sigma, (HL sigma)).
  assert (PA := fun sigma => teq_per _ _ (proj1 (HAB sigma))).
  assert (HBB : forall sigma u u', sty (ty_dsubst sigma A) u u' ->
      teq (ty_subst1 u (ty_dsubst sigma B)) (ty_subst1 u' (ty_dsubst sigma B))).
  { intros sigma; apply (family_eq _ _ (ty_dsubst sigma B'));
      [intros u u'; apply (sty_refl_r _ _ _ (PA sigma)) | intros; apply core_all | apply HAB]. }
  assert (IA : forall rho, com_ok (ty_dsubst (dup rho) A)) by (intros rho; apply IH; size_le).
  assert (IB : forall G, com_ok (ty_subst1 G B)) by (intros G; apply IH; size_le).
  (* The first components. *)
  assert (PF : com_pre A A' a a' (fst t) (fst t') (fst b) (fst b') r).
  { split; [| split; [exact Ea | split; [| split]]].
    - intros sigma; apply HAB.
    - intros tau w Hs; specialize (Ht tau w Hs); cbn [ty_dsubst tm_dsubst] in Ht |- *.
      rewrite sty_sigma in Ht; apply Ht.
    - intros rho; specialize (Hb rho); rewrite ty_dsubst1_sigma in Hb; cbn [ty_dsubst tm_dsubst] in Hb |- *.
      rewrite sty_sigma in Hb; apply Hb.
    - intros tau Hs; specialize (Hab tau Hs); cbn [ty_dsubst tm_dsubst] in Hab |- *.
      rewrite sty_sigma in Hab; apply Hab. }
  assert (HF := fill_com_ksty _ _ _ _ _ _ _ _ _ IA PF).
  destruct (com_ksty _ _ _ _ _ _ _ _ _ r IA PF) as [_ Hrr].
  (* The second components, in the line filled from the first. *)
  assert (PS : com_pre (ty_subst1 (fill A r a (fst t) (fst b)) B)
                 (ty_subst1 (fill A' r a' (fst t') (fst b')) B')
                 a a' (snd t) (snd t') (snd b) (snd b') r).
  { split; [| split; [exact Ea | split; [| split]]].
    - intros sigma; rewrite !ty_dsubst_subst1; apply HAB, HF.
    - intros tau w Hs; specialize (Ht tau w Hs); cbn [ty_dsubst tm_dsubst] in Ht |- *.
      rewrite ty_dsubst_subst1; rewrite sty_sigma in Ht; apply Ht.
      eapply sty_expand_l; [apply whsteps_fill_tube, Hs |].
      cbn [tm_dsubst]; exact (sty_refl_l _ _ _ (PA _) (proj1 Ht)).
    - rewrite line_inst, fill_dsubst1; intros rho; specialize (Hb rho).
      rewrite ty_dsubst1_sigma in Hb; cbn [ty_dsubst tm_dsubst] in Hb |- *.
      rewrite ty_dsubst_subst1; rewrite sty_sigma in Hb; apply Hb.
      exact (Hrr rho).
    - intros tau Hs; specialize (Hab tau Hs); cbn [ty_dsubst tm_dsubst] in Hab |- *.
      rewrite ty_dsubst_subst1; rewrite sty_sigma in Hab; apply Hab.
      eapply sty_expand_l; [apply whsteps_fill_tube, Hs |].
      cbn [tm_dsubst]; exact (sty_refl_l _ _ _ (PA _) (proj1 Hab)). }
  rewrite <- (csubst_id a) in Ha; split.
  - eapply sty_expand_l; [apply whs1, WH_com_sigma; rewrite csubst_id in Ha; exact Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_sigma, Ha' |].
    unfold com_sigma; rewrite ty_dsubst1_sigma; apply sty_sigma; split.
    + eapply sty_expand_l; [apply whs1, WH_fst_beta |].
      eapply sty_expand_r; [apply whs1, WH_fst_beta |].
      exact (proj1 (IH A ltac:(size_le) _ _ _ _ _ _ _ _ r' PF)).
    + intros v Hv; apply (sty_reduce_r _ _ _ _ (whs1 _ _ (WH_fst_beta _ _))) in Hv.
      eapply sty_expand_l; [apply whs1, WH_snd_beta |].
      eapply sty_expand_r; [apply whs1, WH_snd_beta |].
      destruct (IB _ _ _ _ _ _ _ _ _ r' PS) as [Hm _].
      rewrite line_inst, fill_dsubst1 in Hm.
      apply (teq_sty _ _ _ _ (HBB (dscons r' dvar) _ _ (proj1 (PA _) _ _ Hv))), Hm.
  - eapply sty_expand_l; [apply whs1, WH_com_sigma; rewrite csubst_id in Ha; exact Ha |].
    unfold com_sigma; rewrite ty_dsubst1_sigma; apply sty_sigma; split.
    + eapply sty_expand_l; [apply whs1, WH_fst_beta |].
      exact (proj2 (IH A ltac:(size_le) _ _ _ _ _ _ _ _ r PF)).
    + intros v Hv; apply (sty_reduce_r _ _ _ _ (whs1 _ _ (WH_fst_beta _ _))) in Hv.
      eapply sty_expand_l; [apply whs1, WH_snd_beta |].
      destruct (IB _ _ _ _ _ _ _ _ _ r (com_pre_refl_l _ _ _ _ _ _ _ _ _ PS)) as [_ Hr].
      rewrite line_inst, fill_dsubst1 in Hr.
      apply (teq_sty _ _ _ _ (HBB (dscons r dvar) _ _ (proj1 (PA _) _ _ Hv))), Hr.
Qed.

