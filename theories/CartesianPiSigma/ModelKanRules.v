(** The soundness in the model of [ModelValid.v] of C1c's rules for
    the Kan operation: [com] and its congruence, its boundary at
    [r = r'] and at its cofibration, and its equation in each type.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4: Theorem 4.19 (p. 23), that
    compositions are computable, read through [ModelComAll.v]; the
    equations of [com] with its reduct as in the proof of soundness
    (p. 28). Departures:
    - A cofibration under a valuation into the points 0 and 1 holds or
      fails, so each rule is checked by cases on it.
    - When its cofibration holds, [com] reduces to its tube, and its
      reduct in Π, Σ or a path type is related to that tube: in Π by
      coercion of the argument from [r'] to itself.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelPathRules, CartesianPiSigma.Induction,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ModelPathRules.
From Loquat.CartesianPiSigma Require Import Induction.
Import ListNotations.

(** * The reducts of [com] when its cofibration holds *)

Lemma sat_com_pi A B a t b z z' x :
  lineq (TPi A B) (TPi A B) -> sat dvar a ->
  sty (ty_dsubst1 (bdim z') (TPi A B)) x (tm_dsubst1 (bdim z') t) ->
  sty (ty_dsubst1 (bdim z') (TPi A B)) x (com_pi A B (bdim z) (bdim z') a t b).
Proof.
  intros HL Ha H; assert (E := HL z'); rewrite ty_dsubst1_pi in E, H |- *.
  apply teq_pi in E as [EA _]; assert (LA : lineq A A)
    by (intros w; specialize (HL w); rewrite ty_dsubst1_pi, teq_pi in HL; apply HL).
  destruct (teq_per _ _ EA) as [Sy Tr].
  rewrite sty_pi in H |- *; intros u u' Hu.
  eapply sty_expand_r; [eapply whs_step; [apply whstep_com_pi | apply whs1, WH_com_tube, Ha] |].
  change (tm_dsubst1 (bdim z') (app t (fill A (bdim z') cbot abort u')))
    with (app (tm_dsubst1 (bdim z') t) (tm_dsubst1 (bdim z') (fill A (bdim z') cbot abort u'))).
  rewrite fill_dsubst1; apply H.
  destruct (coe_ok _ _ _ _ z' z' (com_ok_all A) LA (Tr _ _ _ (Sy _ _ Hu) Hu)) as [_ Hc].
  exact (Tr _ _ _ Hu (Sy _ _ Hc)).
Qed.

Lemma sat_com_sigma A B a t b z z' x :
  sat dvar a ->
  sty (ty_dsubst1 (bdim z') (TSigma A B)) x (tm_dsubst1 (bdim z') t) ->
  sty (ty_dsubst1 (bdim z') (TSigma A B)) x (com_sigma A B (bdim z) (bdim z') a t b).
Proof.
  intros Ha H; rewrite ty_dsubst1_sigma, sty_sigma in H |- *; destruct H as [H1 H2].
  split.
  - eapply sty_expand_r; [eapply whs_step; [apply WH_fst_beta | apply whs1, WH_com_tube, Ha] |].
    exact H1.
  - intros u Hu.
    eapply sty_expand_r; [eapply whs_step; [apply WH_snd_beta | apply whs1, WH_com_tube, Ha] |].
    exact (H2 u Hu).
Qed.

Lemma whsteps_com_path0_sat A a0 a1 r r' a t b :
  sat dvar a ->
  whsteps (papp (com_path A a0 a1 r r' a t b) d0) (papp (tm_dsubst1 r' t) d0).
Proof.
  intros Ha; unfold com_path.
  eapply whs_step; [apply WH_path_beta |].
  unfold tm_dsubst1 at 1; cbn [tm_dsubst csubst dsubst].
  eapply whs_step; [apply WH_com_tube; right; left; reflexivity |].
  unfold tm_dsubst1; cbn [tm_dsubst csubst dsubst].
  rewrite dsubst_shift_dim, csubst_shift2; cbn [dup dscons dsubst dshift_dim].
  eapply whs_step; [apply WH_split_l; exact Ha |].
  cbn [tm_dsubst dsubst dup dscons dshift]; rewrite !tm_dsubst_comp.
  erewrite tm_dsubst_ext; [apply whs_refl |]; intros [|n]; reflexivity.
Qed.

Lemma whsteps_com_path1_sat A a0 a1 r r' a t b :
  sat dvar a ->
  whsteps (papp (com_path A a0 a1 r r' a t b) d1) (papp (tm_dsubst1 r' t) d1).
Proof.
  intros Ha; unfold com_path.
  eapply whs_step; [apply WH_path_beta |].
  unfold tm_dsubst1 at 1; cbn [tm_dsubst csubst dsubst].
  eapply whs_step; [apply WH_com_tube; right; right; reflexivity |].
  unfold tm_dsubst1; cbn [tm_dsubst csubst dsubst].
  rewrite dsubst_shift_dim, csubst_shift2; cbn [dup dscons dsubst dshift_dim].
  eapply whs_step; [apply WH_split_l; exact Ha |].
  cbn [tm_dsubst dsubst dup dscons dshift]; rewrite !tm_dsubst_comp.
  erewrite tm_dsubst_ext; [apply whs_refl |]; intros [|n]; reflexivity.
Qed.

Lemma sat_com_path A a0 a1 a t b z z' x :
  sat dvar a ->
  sty (ty_dsubst1 (bdim z') (TPath A a0 a1)) x (tm_dsubst1 (bdim z') t) ->
  sty (ty_dsubst1 (bdim z') (TPath A a0 a1)) x
    (com_path A a0 a1 (bdim z) (bdim z') a t b).
Proof.
  intros Ha H; rewrite ty_dsubst1_path, sty_path in H |- *.
  destruct H as (H0 & H0' & H1 & H1'); repeat split; try assumption.
  - eapply sty_expand_l; [apply whsteps_com_path0_sat, Ha | exact H0'].
  - eapply sty_expand_l; [apply whsteps_com_path1_sat, Ha | exact H1'].
Qed.

(** * Kan composition *)

Lemma sat_cl_iff phi a a' rho :
  entails (a :: phi) a' -> entails (a' :: phi) a -> scof phi rho ->
  (sat dvar (csubst (dval rho) a) <-> sat dvar (csubst (dval rho) a')).
Proof.
  intros H H' Hs; rewrite !sat_dval_closed; split; intros X.
  - exact (scof_entails _ _ _ H (scof_cons _ _ _ X Hs)).
  - exact (scof_entails _ _ _ H' (scof_cons _ _ _ X Hs)).
Qed.

(** The hypotheses of [sem_com], at a valuation and related
    substitutions, from the premises of a rule for [com]. *)
Lemma com_args phi Gamma A A' r a a' t t' b b' rho s s' :
  vctx phi Gamma -> vty (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  (forall rho, scof phi rho ->
     (sat dvar (csubst (dval rho) a) <-> sat dvar (csubst (dval rho) a'))) ->
  vtm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  vtm phi Gamma b b' (ty_dsubst1 r A) ->
  vtm (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  scof phi rho -> genv Gamma rho s s' ->
  lineq (ln_cl rho s A) (ln_cl rho s' A') /\
  (sat dvar (csubst (dval rho) a) <-> sat dvar (csubst (dval rho) a')) /\
  (sat dvar (csubst (dval rho) a) -> forall w,
     sty (ty_dsubst1 (bdim w) (ln_cl rho s A)) (tm_dsubst1 (bdim w) (lt_cl rho s t))
       (tm_dsubst1 (bdim w) (lt_cl rho s' t'))) /\
  sty (ty_dsubst1 (bdim (deval rho r)) (ln_cl rho s A)) (tm_cl rho s b) (tm_cl rho s' b') /\
  (sat dvar (csubst (dval rho) a) ->
     sty (ty_dsubst1 (bdim (deval rho r)) (ln_cl rho s A))
       (tm_dsubst1 (bdim (deval rho r)) (lt_cl rho s t)) (tm_cl rho s b)).
Proof.
  intros HG HA Ha Ht Hb Hag Hs He; split; [exact (vty_line _ _ _ _ _ _ _ HA Hs He) |].
  split; [exact (Ha _ Hs) |]; split; [| split].
  - intros X w; rewrite ln_cl_inst, !lt_cl_inst; apply Ht; [| apply genv_dshift, He].
    apply scof_cons; [apply sat_shift_bcons, sat_dval_closed, X | apply scof_shift, Hs].
  - exact (vtm_inst _ _ _ _ _ _ _ _ _ Hb Hs He).
  - intros X; rewrite lt_cl_inst, <- tm_cl_dsubst1.
    apply (vtm_inst _ _ _ _ _ _ _ _ _ Hag); [apply scof_cons; [apply sat_dval_closed, X | exact Hs] |].
    exact (genv_refl_l _ _ _ _ _ HG Hs He).
Qed.

Lemma sem_com_rule phi Gamma A A' r r1 r' r1' a a' t t' b b' :
  vctx phi Gamma -> vty (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  (forall rho, scof phi rho -> deval rho r = deval rho r1) ->
  (forall rho, scof phi rho -> deval rho r' = deval rho r1') ->
  (forall rho, scof phi rho ->
     (sat dvar (csubst (dval rho) a) <-> sat dvar (csubst (dval rho) a'))) ->
  vtm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  vtm phi Gamma b b' (ty_dsubst1 r A) ->
  vtm (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  vtm phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' A).
Proof.
  intros HG HA Hr Hr' Ha Ht Hb Hag rho s s' Hs He.
  destruct (com_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ HG HA Ha Ht Hb Hag Hs He)
    as (HL & Hi & Htt & Hbb & Hg).
  rewrite ty_cl_dsubst1, <- ln_cl_inst, !tm_cl_com, <- (Hr _ Hs), <- (Hr' _ Hs).
  apply sem_com; assumption.
Qed.

Lemma sem_com_refl_rule phi Gamma A r r' a t b :
  vctx phi Gamma -> vty (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  vtm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t A ->
  vtm phi Gamma b b (ty_dsubst1 r A) ->
  vtm (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  (forall rho, scof phi rho -> deval rho r = deval rho r') ->
  vtm phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
Proof.
  intros HG HA Ht Hb Hag Hr rho s s' Hs He.
  assert (Hss := genv_refl_l _ _ _ _ _ HG Hs He).
  destruct (com_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ HG HA (fun _ _ => iff_refl _)
              Ht Hb Hag Hs Hss) as (HL & Hi & Htt & Hbb & Hg).
  assert (L := vty_line _ _ _ _ _ _ _ HA Hs He).
  rewrite ty_cl_dsubst1, <- ln_cl_inst, tm_cl_com, <- (Hr _ Hs).
  eapply sty_trans; [exact (L _) | eapply sem_com_refl; eassumption |].
  exact (vtm_inst _ _ _ _ _ _ _ _ _ Hb Hs He).
Qed.

Lemma sem_com_tube phi Gamma A r r' a t b :
  vtm phi Gamma (com A r r' a t b) (com A r r' a t b) (ty_dsubst1 r' A) ->
  entails phi a ->
  vtm phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
Proof.
  intros H Ha; apply vtm_red_r; [exact H |]; intros rho s Hs.
  rewrite tm_cl_com, tm_cl_dsubst1, <- lt_cl_inst; apply whs1, WH_com_tube.
  apply sat_dval_closed, (scof_entails _ _ _ Ha Hs).
Qed.

(** [com] in [bool] whose tube and base are a constant [c]. *)
Lemma sem_com_const phi Gamma r r' a t b c :
  (c = ttrue \/ c = tfalse) ->
  vtm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t c TBool ->
  vtm phi Gamma b c TBool -> vtm phi Gamma (com TBool r r' a t b) c TBool.
Proof.
  intros Ec Ht Hb rho s s' Hs He.
  assert (Cc : forall rho s, tm_cl rho s c = c) by (destruct Ec as [-> | ->]; reflexivity).
  rewrite tm_cl_com; specialize (Ht (bcons (deval rho r') rho) s s');
    specialize (Hb rho s s' Hs He); rewrite Cc in Ht, Hb |- *.
  change (ty_cl rho s TBool) with TBool in Hb |- *; change (ln_cl rho s TBool) with TBool.
  destruct (sat_dec dvar (csubst (dval rho) a)) as [Ha | Ha].
  - eapply sty_expand_l; [apply whs1, WH_com_tube, Ha |].
    rewrite lt_cl_inst; apply Ht; [| apply genv_dshift, He].
    apply scof_cons; [apply sat_shift_bcons, sat_dval_closed, Ha | apply scof_shift, Hs].
  - eapply sty_expand_l; [apply whs1, WH_com_bool, Ha | exact Hb].
Qed.

(** [com] equal to its reduct, in a type whose reduct is related to
    the tube when the cofibration holds. *)
Lemma sem_com_red phi Gamma A r r' a t b R :
  vctx phi Gamma -> vty (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  vtm phi Gamma (com A r r' a t b) (com A r r' a t b) (ty_dsubst1 r' A) ->
  (forall rho s, ~ sat dvar (csubst (dval rho) a) ->
     whstep (tm_cl rho s (com A r r' a t b)) (tm_cl rho s R)) ->
  (forall rho s x, lineq (ln_cl rho s A) (ln_cl rho s A) ->
     sat dvar (csubst (dval rho) a) ->
     sty (ty_dsubst1 (bdim (deval rho r')) (ln_cl rho s A)) x
       (tm_dsubst1 (bdim (deval rho r')) (lt_cl rho s t)) ->
     sty (ty_dsubst1 (bdim (deval rho r')) (ln_cl rho s A)) x (tm_cl rho s R)) ->
  vtm phi Gamma (com A r r' a t b) R (ty_dsubst1 r' A).
Proof.
  intros HG HA Hc Hn Hy rho s s' Hs He; assert (X := Hc _ _ _ Hs He).
  rewrite ty_cl_dsubst1, <- ln_cl_inst in X |- *.
  destruct (sat_dec dvar (csubst (dval rho) a)) as [Ha | Ha].
  - assert (L := vty_line _ _ _ _ _ _ _ HA Hs He).
    assert (L' := vty_line _ _ _ _ _ _ _ HA Hs (genv_refl_r _ _ _ _ _ HG Hs He)).
    rewrite (tm_cl_com rho s') in X.
    apply (sty_reduce_r _ _ _ _ (whs1 _ _ (WH_com_tube _ _ _ _ _ _ Ha))) in X.
    apply (teq_sty _ _ _ _ (teq_sym _ _ (L _))), Hy; [exact L' | exact Ha |].
    apply (teq_sty _ _ _ _ (L _)), X.
  - apply (sty_reduce_r _ _ _ _ (whs1 _ _ (Hn _ _ Ha))), X.
Qed.

Lemma tm_cl_com_pi rho s A B r r' a t b :
  tm_cl rho s (com_pi A B r r' a t b)
  = com_pi (ln_cl rho s A) (ty_subst (up (dlift s)) (ty_dsubst (dup (dval rho)) B))
      (bdim (deval rho r)) (bdim (deval rho r')) (csubst (dval rho) a)
      (lt_cl rho s t) (tm_cl rho s b).
Proof. unfold tm_cl; rewrite tm_dsubst_com_pi, tm_subst_com_pi, !dsubst_dval; reflexivity. Qed.

Lemma tm_cl_com_sigma rho s A B r r' a t b :
  tm_cl rho s (com_sigma A B r r' a t b)
  = com_sigma (ln_cl rho s A) (ty_subst (up (dlift s)) (ty_dsubst (dup (dval rho)) B))
      (bdim (deval rho r)) (bdim (deval rho r')) (csubst (dval rho) a)
      (lt_cl rho s t) (tm_cl rho s b).
Proof.
  unfold tm_cl; rewrite tm_dsubst_com_sigma, tm_subst_com_sigma, !dsubst_dval; reflexivity.
Qed.

Lemma tm_cl_com_path rho s A a0 a1 r r' a t b :
  tm_cl rho s (com_path A a0 a1 r r' a t b)
  = com_path (ty_subst (dlift (dlift s)) (ty_dsubst (dup (dup (dval rho))) A))
      (lt_cl rho s a0) (lt_cl rho s a1)
      (bdim (deval rho r)) (bdim (deval rho r')) (csubst (dval rho) a)
      (lt_cl rho s t) (tm_cl rho s b).
Proof.
  unfold tm_cl; rewrite tm_dsubst_com_path, tm_subst_com_path, !dsubst_dval; reflexivity.
Qed.

Lemma sem_com_pi phi Gamma A B r r' a t b :
  vctx phi Gamma -> vty (cshift_ctx phi) (dshift_ctx Gamma) (TPi A B) (TPi A B) ->
  vtm phi Gamma (com (TPi A B) r r' a t b) (com (TPi A B) r r' a t b)
    (ty_dsubst1 r' (TPi A B)) ->
  vtm phi Gamma (com (TPi A B) r r' a t b) (com_pi A B r r' a t b)
    (ty_dsubst1 r' (TPi A B)).
Proof.
  intros HG HA Hc; apply (sem_com_red _ _ _ _ _ _ _ _ _ HG HA Hc).
  - intros rho s Ha; rewrite tm_cl_com, tm_cl_com_pi; apply WH_com_pi, Ha.
  - intros rho s x HL Ha; rewrite tm_cl_com_pi; apply sat_com_pi; assumption.
Qed.

Lemma sem_com_sigma phi Gamma A B r r' a t b :
  vctx phi Gamma -> vty (cshift_ctx phi) (dshift_ctx Gamma) (TSigma A B) (TSigma A B) ->
  vtm phi Gamma (com (TSigma A B) r r' a t b) (com (TSigma A B) r r' a t b)
    (ty_dsubst1 r' (TSigma A B)) ->
  vtm phi Gamma (com (TSigma A B) r r' a t b) (com_sigma A B r r' a t b)
    (ty_dsubst1 r' (TSigma A B)).
Proof.
  intros HG HA Hc; apply (sem_com_red _ _ _ _ _ _ _ _ _ HG HA Hc).
  - intros rho s Ha; rewrite tm_cl_com, tm_cl_com_sigma; apply WH_com_sigma, Ha.
  - intros rho s x _ Ha; rewrite tm_cl_com_sigma; apply sat_com_sigma, Ha.
Qed.

Lemma sem_com_path phi Gamma A a0 a1 r r' a t b :
  vctx phi Gamma ->
  vty (cshift_ctx phi) (dshift_ctx Gamma) (TPath A a0 a1) (TPath A a0 a1) ->
  vtm phi Gamma (com (TPath A a0 a1) r r' a t b) (com (TPath A a0 a1) r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)) ->
  vtm phi Gamma (com (TPath A a0 a1) r r' a t b) (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof.
  intros HG HA Hc; apply (sem_com_red _ _ _ _ _ _ _ _ _ HG HA Hc).
  - intros rho s Ha; rewrite tm_cl_com, tm_cl_com_path; apply WH_com_path, Ha.
  - intros rho s x _ Ha; rewrite tm_cl_com_path; apply sat_com_path, Ha.
Qed.
