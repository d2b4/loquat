(** Kan composition in C2's model (Model.v), fourth part: the case of
    path types, given [com_ok] at smaller lines, with the right line
    without a face.

    Source: Written here, following C1c's ModelComPath.v (CartesianPiSigma),
    whose [com_ok_path] this restates over any dimensions, and C2's
    OpenKanPath.v, whose algebra of [com_path] at instances it follows;
    through them Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §4, Theorem 4.19 (p. 23), through the reduction rule
    of composition in path types (Angiuli et al., MSCS 31, 2021, §2.10,
    p. 447, which C2's [com_path] follows). Departure from C1c's: C2's
    model relates paths at every dimension, not only at their endpoints
    (Model.v), so the composition under [Λx] is related, with the
    path's variable free, by [com_ksty] in the line of the path type,
    whose tube [com_path_tube] is the tube applied to [x] or an
    endpoint ([tube_on_a], [tube_on_0], [tube_on_1]).

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.ModelCom, CartesianGlue.KanTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export ModelCom.
From Loquat.CartesianGlue Require Import KanTyping.
Import ListNotations.

(** * Path types *)

(** The line under [Λx] in [com_path] has the line's variable at index
    0 and the path's at 1; its instances are those of the path type's
    type. *)
Lemma path_line_dsubst sigma A :
  ty_dsubst sigma (ty_dsubst dswap A)
  = ty_dsubst1 (sigma 1) (ty_dsubst (dup (dscons (sigma 0) (fun n => sigma (S (S n))))) A).
Proof.
  unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext.
  intros [|[|n]]; cbn; [reflexivity | |]; symmetry; apply dsubst_shift_dim.
Qed.

Lemma path_line_dscons w tau A :
  ty_dsubst (dscons w tau) (ty_dsubst dswap A)
  = ty_dsubst1 (tau 0) (ty_dsubst (dup (dscons w (fun n => tau (S n)))) A).
Proof. apply path_line_dsubst. Qed.

Lemma path_line_end s r A :
  ty_dsubst (dscons s dvar) (ty_dsubst1 (dshift_dim r) (ty_dsubst dswap A))
  = ty_dsubst1 s (ty_dsubst (dup (dscons r dvar)) A).
Proof.
  unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext.
  intros [|[|n]]; cbn; try reflexivity; destruct r; reflexivity.
Qed.

Lemma path_type_inst tau r A :
  ty_dsubst (dup tau) (ty_dsubst (dup (dscons r dvar)) A)
  = ty_dsubst (dup (dscons (dsubst tau r) tau)) A.
Proof.
  rewrite ty_dsubst_comp; apply ty_dsubst_ext.
  intros [|[|n]]; cbn; [reflexivity | apply dsubst_up_shift | reflexivity].
Qed.

Lemma dsubst_shift tau r : dsubst tau (dshift_dim r) = dsubst (fun n => tau (S n)) r.
Proof. destruct r; reflexivity. Qed.

Lemma csubst_cshift tau a : csubst tau (cshift a) = csubst (fun n => tau (S n)) a.
Proof. unfold cshift; rewrite csubst_comp; apply csubst_ext; reflexivity. Qed.

Lemma tm_dsubst_dshift tau t : tm_dsubst tau (tm_dshift t) = tm_dsubst (fun n => tau (S n)) t.
Proof. unfold tm_dshift; rewrite tm_dsubst_comp; apply tm_dsubst_ext; reflexivity. Qed.

Lemma sat_com_path_cof tau a :
  sat dvar (csubst tau (com_path_cof a)) <->
  sat dvar (csubst (fun n => tau (S n)) a) \/ tau 0 = d0 \/ tau 0 = d1.
Proof.
  unfold com_path_cof; cbn [csubst sat dsubst]; rewrite csubst_cshift, !dsubst_id; reflexivity.
Qed.

(** The tube of [com_path] at an instance, case by case. *)
Lemma tube_on_a w tau e0 e1 a t :
  sat dvar (csubst (fun n => tau (S n)) a) ->
  whsteps (tm_dsubst (dscons w tau) (com_path_tube e0 e1 a t))
    (papp (tm_dsubst (dscons w (fun n => tau (S n))) t) (tau 0)).
Proof.
  intros H; unfold com_path_tube; cbn [tm_dsubst]; apply whs1.
  rewrite tm_dsubst_comp, (tm_dsubst_ext t _ (dscons w (fun n => tau (S n)))) by (intros [|n]; reflexivity).
  apply WH_split_l; rewrite !csubst_cshift; exact H.
Qed.

Lemma tube_on_0 w tau e0 e1 a t :
  ~ sat dvar (csubst (fun n => tau (S n)) a) -> tau 0 = d0 ->
  whsteps (tm_dsubst (dscons w tau) (com_path_tube e0 e1 a t))
    (tm_dsubst (dscons w (fun n => tau (S n))) e0).
Proof.
  intros H E; unfold com_path_tube; cbn [tm_dsubst].
  eapply whs_step; [apply WH_split_r; [rewrite !csubst_cshift; exact H | cbn; rewrite E; left; reflexivity] |].
  apply whs1; rewrite tm_dsubst_comp, (tm_dsubst_ext e0 _ (dscons w (fun n => tau (S n))))
    by (intros [|n]; reflexivity).
  apply WH_split_l; cbn; rewrite E; reflexivity.
Qed.

Lemma tube_on_1 w tau e0 e1 a t :
  ~ sat dvar (csubst (fun n => tau (S n)) a) -> tau 0 = d1 ->
  whsteps (tm_dsubst (dscons w tau) (com_path_tube e0 e1 a t))
    (tm_dsubst (dscons w (fun n => tau (S n))) e1).
Proof.
  intros H E; unfold com_path_tube; cbn [tm_dsubst].
  eapply whs_step; [apply WH_split_r; [rewrite !csubst_cshift; exact H | cbn; rewrite E; right; reflexivity] |].
  apply whs1; rewrite !tm_dsubst_comp, (tm_dsubst_ext e1 _ (dscons w (fun n => tau (S n))))
    by (intros [|n]; reflexivity).
  apply WH_split_r; cbn; rewrite E; [discriminate | reflexivity].
Qed.

Lemma com_ok_path A e0 e1 A' a a' t t' b b' r r' :
  (forall C, ty_msize C < ty_msize (TPath A e0 e1) -> com_ok C) ->
  face A' = None -> ~ sat dvar a -> com_goal (TPath A e0 e1) A' a a' t t' b b' r r'.
Proof.
  intros IH EA' Ha (HL & Ea & Ht & Hb & Hab).
  assert (Ha' : ~ sat dvar a') by (rewrite <- (csubst_id a'), <- Ea, csubst_id; exact Ha).
  assert (H0 := kteq_teq _ _ HL); destruct A' as [| | | A' e0' e1' |]; no_mixed H0; clear H0.
  assert (EP : forall sigma, _) by (intros sigma; exact (proj1 (teq_path _ _ _ _ _ _) (HL sigma))).
  (* The line under [Λx], with the path's variable free. *)
  assert (KL : kteq (ty_dsubst dswap A) (ty_dsubst dswap A')).
  { intros sigma; rewrite !path_line_dsubst; apply EP. }
  assert (PL := fun sigma => teq_per _ _ (KL sigma)).
  assert (PP : com_pre (ty_dsubst dswap A) (ty_dsubst dswap A') (com_path_cof a) (com_path_cof a')
                 (com_path_tube e0 e1 a t) (com_path_tube e0' e1' a' t')
                 (com_path_base b) (com_path_base b') (dshift_dim r)).
  { split; [exact KL | split; [| split; [| split]]].
    - intros tau; rewrite !sat_com_path_cof, Ea; reflexivity.
    - intros tau w Hs; apply sat_com_path_cof in Hs.
      destruct (sat_dec dvar (csubst (fun n => tau (S n)) a)) as [Ha1 | Ha1].
      + assert (Ha1' := proj1 (Ea _) Ha1).
        eapply sty_expand_l; [apply tube_on_a, Ha1 |].
        eapply sty_expand_r; [apply tube_on_a, Ha1' |].
        specialize (Ht _ w Ha1); cbn [ty_dsubst] in Ht; rewrite sty_path in Ht.
        rewrite path_line_dscons; exact (proj1 Ht (tau 0)).
      + assert (Ha1' : ~ sat dvar (csubst (fun n => tau (S n)) a')) by (rewrite <- Ea; exact Ha1).
        rewrite path_line_dscons.
        destruct Hs as [Hs | [E | E]]; [contradiction | |].
        * eapply sty_expand_l; [apply tube_on_0; assumption |].
          eapply sty_expand_r; [apply tube_on_0; assumption |].
          rewrite E; apply EP.
        * eapply sty_expand_l; [apply tube_on_1; assumption |].
          eapply sty_expand_r; [apply tube_on_1; assumption |].
          rewrite E; apply EP.
    - intros rho; rewrite <- ty_dsubst_inst, path_line_dscons, dsubst_shift.
      unfold com_path_base; cbn [tm_dsubst]; rewrite !tm_dsubst_dshift.
      specialize (Hb (fun n => rho (S n))); rewrite ty_dsubst1_path in Hb; cbn [ty_dsubst tm_dsubst] in Hb.
      rewrite sty_path, path_type_inst in Hb; exact (proj1 Hb (rho 0)).
    - intros tau Hs; apply sat_com_path_cof in Hs.
      rewrite dsubst_shift; unfold com_path_base; cbn [tm_dsubst]; rewrite tm_dsubst_dshift.
      assert (PT := PL (dscons (dsubst (fun n => tau (S n)) r) tau)).
      rewrite path_line_dscons in PT |- *.
      destruct (sat_dec dvar (csubst (fun n => tau (S n)) a)) as [Ha1 | Ha1].
      + eapply sty_expand_l; [apply tube_on_a, Ha1 |].
        specialize (Hab _ Ha1); cbn [ty_dsubst] in Hab; rewrite sty_path in Hab.
        exact (proj1 Hab (tau 0)).
      + specialize (Hb (fun n => tau (S n))); rewrite ty_dsubst1_path in Hb; cbn [ty_dsubst tm_dsubst] in Hb.
        rewrite sty_path, path_type_inst, <- !tm_dsubst_inst in Hb.
        change (dsubst tau (dvar 0)) with (tau 0).
        destruct Hs as [Hs | [E | E]]; [contradiction | |]; rewrite E in PT |- *.
        * eapply sty_expand_l; [apply tube_on_0; assumption |].
          apply (proj1 PT), (proj1 (proj2 Hb)).
        * eapply sty_expand_l; [apply tube_on_1; assumption |].
          apply (proj1 PT), (proj1 (proj2 (proj2 (proj2 Hb)))). }
  assert (IL : forall rho, com_ok (ty_dsubst (dup rho) (ty_dsubst dswap A)))
    by (intros rho; apply IH; size_le).
  destruct (com_ksty _ _ _ _ _ _ _ _ _ (dshift_dim r') IL PP) as [K1 _].
  destruct (com_ksty _ _ _ _ _ _ _ _ _ (dshift_dim r) IL PP) as [_ K2].
  split.
  - eapply sty_expand_l; [apply whs1, WH_com_path, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_path, Ha' |].
    destruct (EP (dscons r' dvar)) as (EA & E0 & E1).
    assert (P0 := teq_per _ _ (EA d0)); assert (P1 := teq_per _ _ (EA d1)).
    rewrite ty_dsubst1_path; apply sty_path; split; [| repeat split].
    + intros s; rewrite !com_path_parts.
      eapply sty_expand_l; [apply whs1, WH_path_beta |].
      eapply sty_expand_r; [apply whs1, WH_path_beta |].
      specialize (K1 (dscons s dvar)); rewrite path_line_end in K1; exact K1.
    + eapply sty_expand_l; [apply whsteps_com_path0, Ha |]; exact (sty_refl_l _ _ _ P0 E0).
    + eapply sty_expand_l; [apply whsteps_com_path0, Ha' |]; exact (proj1 P0 _ _ E0).
    + eapply sty_expand_l; [apply whsteps_com_path1, Ha |]; exact (sty_refl_l _ _ _ P1 E1).
    + eapply sty_expand_l; [apply whsteps_com_path1, Ha' |]; exact (proj1 P1 _ _ E1).
  - eapply sty_expand_l; [apply whs1, WH_com_path, Ha |].
    destruct (EP (dscons r dvar)) as (EA & E0 & E1).
    assert (P0 := teq_per _ _ (EA d0)); assert (P1 := teq_per _ _ (EA d1)).
    assert (Hb0 := ksty_sty _ _ _ Hb); rewrite ty_dsubst1_path, sty_path in Hb0.
    destruct Hb0 as (_ & B0 & _ & B1 & _).
    rewrite ty_dsubst1_path; apply sty_path; split; [| repeat split; try assumption].
    + intros s; rewrite com_path_parts.
      eapply sty_expand_l; [apply whs1, WH_path_beta |].
      specialize (K2 (dscons s dvar)); rewrite path_line_end in K2.
      replace (papp b s) with (tm_dsubst (dscons s dvar) (com_path_base b)); [exact K2 |].
      unfold com_path_base; cbn [tm_dsubst].
      change (tm_dsubst (dscons s dvar) (tm_dshift b)) with (tm_dsubst1 s (tm_dshift b)).
      rewrite tm_dsubst1_shift; reflexivity.
    + eapply sty_expand_l; [apply whsteps_com_path0, Ha |]; exact (sty_refl_l _ _ _ P0 E0).
    + eapply sty_expand_l; [apply whsteps_com_path1, Ha |]; exact (sty_refl_l _ _ _ P1 E1).
Qed.
