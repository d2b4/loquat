(** The soundness in the model of [ModelValid.v] of C1c's rules for
    path types: abstraction, application at equal dimensions, β, η and
    the endpoints.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Lemma 4.13 (p. 20), with C1c's
    rules of [Typing.v]; over the points 0 and 1 a path is related by
    its endpoints.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelRules, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ModelRules.
Import ListNotations.

(** An endpoint of a valid abstraction, read at the closed line. *)
Lemma vtm_end phi Gamma t a r A rho s s' :
  vtm phi Gamma (tm_dsubst1 r t) a (ty_dsubst1 r A) -> scof phi rho ->
  genv Gamma rho s s' ->
  sty (ty_dsubst1 (bdim (deval rho r)) (ln_cl rho s A))
    (tm_dsubst1 (bdim (deval rho r)) (lt_cl rho s t)) (tm_cl rho s' a).
Proof.
  intros H Hs He; rewrite ln_cl_inst, lt_cl_inst, <- ty_cl_dsubst1, <- tm_cl_dsubst1.
  exact (H _ _ _ Hs He).
Qed.

Lemma tm_cl_dshift z rho s t :
  tm_cl (bcons z rho) s (tm_dshift t) = tm_cl rho s t.
Proof. unfold tm_cl, tm_dshift; now rewrite tm_dsubst_comp. Qed.

Lemma bdim_inj z z' : bdim z = bdim z' -> z = z'.
Proof. now destruct z, z'. Qed.

Lemma deval_entails phi rho r r' :
  entails phi (ceq r r') -> scof phi rho -> deval rho r = deval rho r'.
Proof.
  intros H Hs; apply bdim_inj; rewrite <- !dsubst_dval; exact (scof_entails _ _ _ H Hs).
Qed.

Lemma sem_plam phi Gamma A t a0 a1 :
  vctx phi Gamma -> vty (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  vtm phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  vtm phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  vtm phi Gamma (plam t) (plam t) (TPath A a0 a1).
Proof.
  intros HG HA H0 H1 rho s s' Hs He.
  assert (He0 := genv_refl_l _ _ _ _ _ HG Hs He).
  assert (He1 := genv_sym _ _ _ _ _ HG Hs He).
  assert (L := vty_line _ _ _ _ _ _ _ HA Hs He).
  rewrite ty_cl_path, !tm_cl_plam; apply sty_path;
    repeat split; (eapply sty_expand_l; [apply whs1, WH_path_beta |]).
  - exact (vtm_end _ _ _ _ _ _ _ _ _ H0 Hs He0).
  - apply (teq_sty _ _ _ _ (L false)), (vtm_end _ _ _ _ _ _ _ _ _ H0 Hs He1).
  - exact (vtm_end _ _ _ _ _ _ _ _ _ H1 Hs He0).
  - apply (teq_sty _ _ _ _ (L true)), (vtm_end _ _ _ _ _ _ _ _ _ H1 Hs He1).
Qed.

Lemma sty_reduce_l A t t1 t' : whsteps t t1 -> sty A t t' -> sty A t1 t'.
Proof. intros H; apply (sty_whsteps A _ _ t' H). Qed.

Lemma sem_plam_eq phi Gamma A t t' a0 a1 :
  vctx phi Gamma -> vty (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  vtm phi Gamma (plam t) (plam t) (TPath A a0 a1) ->
  vtm (cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  vtm phi Gamma (plam t) (plam t') (TPath A a0 a1).
Proof.
  intros HG HA Hp Ht rho s s' Hs He.
  assert (He1 := genv_refl_r _ _ _ _ _ HG Hs He).
  assert (L := vty_line _ _ _ _ _ _ _ HA Hs He).
  assert (Z : forall z, sty (ty_dsubst1 (bdim z) (ln_cl rho s A))
      (tm_dsubst1 (bdim z) (lt_cl rho s' t)) (tm_dsubst1 (bdim z) (lt_cl rho s' t'))).
  { intros z; apply (teq_sty _ _ _ _ (L z)); rewrite ln_cl_inst, !lt_cl_inst.
    apply Ht; [apply scof_shift, Hs | apply genv_dshift, He1]. }
  assert (X := Hp _ _ _ Hs He); rewrite ty_cl_path, !tm_cl_plam, sty_path in X |- *.
  destruct X as (X0 & X0' & X1 & X1'); repeat split; try assumption;
    (eapply sty_expand_l; [apply whs1, WH_path_beta |]).
  - apply (sty_reduce_l _ _ _ _ (whs1 _ _ (WH_path_beta _ _))) in X0'.
    exact (sty_trans _ _ _ _ _ (L false) (sty_sym _ _ _ _ (L false) (Z false)) X0').
  - apply (sty_reduce_l _ _ _ _ (whs1 _ _ (WH_path_beta _ _))) in X1'.
    exact (sty_trans _ _ _ _ _ (L true) (sty_sym _ _ _ _ (L true) (Z true)) X1').
Qed.

(** The endpoints of a valid path type are lines equal at each point,
    and partial equivalences there. *)
Lemma vty_path_per phi Gamma A a0 a1 rho s s' z :
  vty phi Gamma (TPath A a0 a1) (TPath A a0 a1) -> scof phi rho ->
  genv Gamma rho s s' -> sty_per (ty_dsubst1 (bdim z) (ln_cl rho s A)).
Proof.
  intros H Hs He; assert (E := H _ _ _ Hs He); rewrite !ty_cl_path in E.
  apply teq_path in E as (HZ & _); exact (teq_per _ _ (HZ z)).
Qed.

Lemma sem_papp phi Gamma A a0 a1 t t' r r' :
  vty phi Gamma (TPath A a0 a1) (TPath A a0 a1) ->
  vtm phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
  vtm phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A).
Proof.
  intros HP H Hr rho s s' Hs He; assert (X := H _ _ _ Hs He).
  rewrite ty_cl_path, sty_path in X; destruct X as (X0 & X0' & X1 & X1').
  rewrite ty_cl_dsubst1, !tm_cl_papp, <- (deval_entails _ _ _ _ Hr Hs), <- ln_cl_inst.
  assert (P := fun z => vty_path_per _ _ _ _ _ _ _ _ z HP Hs He).
  destruct (deval rho r); [destruct (P true) as [Sy Tr] | destruct (P false) as [Sy Tr]].
  - exact (Tr _ _ _ X1 (Sy _ _ X1')).
  - exact (Tr _ _ _ X0 (Sy _ _ X0')).
Qed.

Lemma sem_path_beta phi Gamma A t r :
  vtm phi Gamma (papp (plam t) r) (papp (plam t) r) (ty_dsubst1 r A) ->
  vtm phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros H; apply vtm_red_r; [exact H |]; intros rho s Hs.
  rewrite tm_cl_papp, tm_cl_plam, tm_cl_dsubst1, <- lt_cl_inst; apply whs1, WH_path_beta.
Qed.

Lemma sem_path_eta phi Gamma A a0 a1 t :
  vtm phi Gamma t t (TPath A a0 a1) ->
  vtm phi Gamma t (plam (papp (tm_dshift t) (dvar 0))) (TPath A a0 a1).
Proof.
  intros H rho s s' Hs He; assert (X := H _ _ _ Hs He).
  rewrite ty_cl_path, sty_path in X |- *; destruct X as (X0 & X0' & X1 & X1').
  rewrite tm_cl_plam; repeat split; try assumption;
    (eapply sty_expand_l; [apply whs1, WH_path_beta |]).
  - change d0 with (bdim false); rewrite lt_cl_inst, tm_cl_papp, tm_cl_dshift; exact X0'.
  - change d1 with (bdim true); rewrite lt_cl_inst, tm_cl_papp, tm_cl_dshift; exact X1'.
Qed.

Lemma sem_papp0 phi Gamma A a0 a1 t :
  vty phi Gamma (TPath A a0 a1) (TPath A a0 a1) ->
  vtm phi Gamma t t (TPath A a0 a1) ->
  vtm phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A).
Proof.
  intros HP H rho s s' Hs He; assert (X := H _ _ _ Hs He).
  assert (E := HP _ _ _ Hs He); rewrite !ty_cl_path in E.
  apply teq_path in E as (_ & E0 & _).
  rewrite ty_cl_path, sty_path in X; destruct X as (X0 & _).
  rewrite ty_cl_dsubst1, tm_cl_papp; cbn [deval bdim]; rewrite <- (ln_cl_inst false).
  exact (proj2 (vty_path_per _ _ _ _ _ _ _ _ false HP Hs He) _ _ _ X0 E0).
Qed.

Lemma sem_papp1 phi Gamma A a0 a1 t :
  vty phi Gamma (TPath A a0 a1) (TPath A a0 a1) ->
  vtm phi Gamma t t (TPath A a0 a1) ->
  vtm phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A).
Proof.
  intros HP H rho s s' Hs He; assert (X := H _ _ _ Hs He).
  assert (E := HP _ _ _ Hs He); rewrite !ty_cl_path in E.
  apply teq_path in E as (_ & _ & E1).
  rewrite ty_cl_path, sty_path in X; destruct X as (_ & _ & X1 & _).
  rewrite ty_cl_dsubst1, tm_cl_papp; cbn [deval bdim]; rewrite <- (ln_cl_inst true).
  exact (proj2 (vty_path_per _ _ _ _ _ _ _ _ true HP Hs He) _ _ _ X1 E1).
Qed.
