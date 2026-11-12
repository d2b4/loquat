(** The soundness in the model of [ModelValid.v] of C1c's rules for
    types, variables, booleans, Π and Σ, and of the path type's
    congruence: each rule's conclusion is
    valid when its premises are, stated for equality, so that a typing
    rule is the case of equal sides.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Lemmas 4.8 (Π types, pp. 17–18),
    4.9 (Σ types, pp. 18–19) and 4.10 (natural numbers, p. 19, read for
    booleans), whose rules of [Γ ⊨ J] the proof of Theorem 4.3 derives
    from it (pp. 28–29), and Lemma 4.13 (1) (p. 20) for the path type,
    with C1c's rules of [Typing.v].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ModelValid.
Import ListNotations.

(** * Closing the constructors *)

Lemma ty_cl_bool rho s : ty_cl rho s TBool = TBool.
Proof. reflexivity. Qed.

Lemma ty_cl_pi rho s A B :
  ty_cl rho s (TPi A B) = TPi (ty_cl rho s A) (ty_subst (up s) (ty_dsubst (dval rho) B)).
Proof. reflexivity. Qed.

Lemma ty_cl_sigma rho s A B :
  ty_cl rho s (TSigma A B)
  = TSigma (ty_cl rho s A) (ty_subst (up s) (ty_dsubst (dval rho) B)).
Proof. reflexivity. Qed.

Lemma ty_cl_path rho s A a0 a1 :
  ty_cl rho s (TPath A a0 a1) = TPath (ln_cl rho s A) (tm_cl rho s a0) (tm_cl rho s a1).
Proof. reflexivity. Qed.

Lemma tm_cl_lam rho s t :
  tm_cl rho s (lam t) = lam (tm_subst (up s) (tm_dsubst (dval rho) t)).
Proof. reflexivity. Qed.

Lemma tm_cl_plam rho s t : tm_cl rho s (plam t) = plam (lt_cl rho s t).
Proof. reflexivity. Qed.

Lemma tm_cl_papp rho s t r :
  tm_cl rho s (papp t r) = papp (tm_cl rho s t) (bdim (deval rho r)).
Proof. unfold tm_cl; cbn [tm_dsubst tm_subst]; now rewrite dsubst_dval. Qed.

Lemma tm_cl_com rho s A r r' a t b :
  tm_cl rho s (com A r r' a t b)
  = com (ln_cl rho s A) (bdim (deval rho r)) (bdim (deval rho r'))
      (csubst (dval rho) a) (lt_cl rho s t) (tm_cl rho s b).
Proof. unfold tm_cl; cbn [tm_dsubst tm_subst]; now rewrite !dsubst_dval. Qed.

(** The closing of a family at a term. *)
Lemma bd_cl_inst rho s v B :
  ty_subst1 v (ty_subst (up s) (ty_dsubst (dval rho) B)) = ty_cl rho (scons v s) B.
Proof. apply ty_subst1_up. Qed.

Lemma tm_bd_cl_inst rho s v t :
  tm_subst1 v (tm_subst (up s) (tm_dsubst (dval rho) t)) = tm_cl rho (scons v s) t.
Proof. apply tm_subst1_up. Qed.

(** The family of a valid Π or Σ type sends related terms to equal
    types. *)
Lemma vty_family phi Gamma A B rho s s' u u' :
  vty phi (A :: Gamma) B B -> scof phi rho -> genv Gamma rho s s' ->
  sty (ty_cl rho s A) u u' ->
  teq (ty_cl rho (scons u s) B) (ty_cl rho (scons u' s') B).
Proof. intros HB Hs He Hu; apply HB; [exact Hs | exact (genv_cons _ _ _ _ _ _ _ He Hu)]. Qed.

(** * Types *)

Lemma sem_bool phi Gamma : vty phi Gamma TBool TBool.
Proof. intros rho s s' _ _; exact teq_bool. Qed.

Lemma sem_pi phi Gamma A A' B B' :
  vty phi Gamma A A' -> vty phi (A :: Gamma) B B' ->
  vty phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros HA HB rho s s' Hs He; rewrite !ty_cl_pi; apply teq_pi; split; [now apply HA |].
  intros u u' Hu; rewrite !bd_cl_inst; apply HB; [exact Hs |].
  exact (genv_cons _ _ _ _ _ _ _ He Hu).
Qed.

Lemma sem_sigma phi Gamma A A' B B' :
  vty phi Gamma A A' -> vty phi (A :: Gamma) B B' ->
  vty phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros HA HB rho s s' Hs He; rewrite !ty_cl_sigma; apply teq_sigma; split;
    [now apply HA |].
  intros u u' Hu; rewrite !bd_cl_inst; apply HB; [exact Hs |].
  exact (genv_cons _ _ _ _ _ _ _ He Hu).
Qed.

(** A valid type under a binder of a dimension is a line equal to
    itself at both points. *)
Lemma vty_line phi Gamma A A' rho s s' :
  vty (cshift_ctx phi) (dshift_ctx Gamma) A A' -> scof phi rho ->
  genv Gamma rho s s' -> lineq (ln_cl rho s A) (ln_cl rho s' A').
Proof.
  intros HA Hs He z; rewrite !ln_cl_inst; apply HA;
    [apply scof_shift, Hs | apply genv_dshift, He].
Qed.

(** A valid term at an instance of a line, read at the line. *)
Lemma vtm_inst phi Gamma t u r A rho s s' :
  vtm phi Gamma t u (ty_dsubst1 r A) -> scof phi rho -> genv Gamma rho s s' ->
  sty (ty_dsubst1 (bdim (deval rho r)) (ln_cl rho s A)) (tm_cl rho s t) (tm_cl rho s' u).
Proof. intros H Hs He; rewrite ln_cl_inst, <- ty_cl_dsubst1; exact (H _ _ _ Hs He). Qed.

Lemma sem_path phi Gamma A A' a0 a0' a1 a1' :
  vty (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  vtm phi Gamma a0 a0' (ty_dsubst1 d0 A) -> vtm phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  vty phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros HA H0 H1 rho s s' Hs He; rewrite !ty_cl_path; apply teq_path; split;
    [exact (vty_line _ _ _ _ _ _ _ HA Hs He) |].
  split; [exact (vtm_inst _ _ _ _ _ _ _ _ _ H0 Hs He)
         | exact (vtm_inst _ _ _ _ _ _ _ _ _ H1 Hs He)].
Qed.

(** * Variables and booleans *)

Lemma sem_var phi Gamma n A :
  in_ctx Gamma n A -> vtm phi Gamma (var n) (var n) A.
Proof. intros H rho s s' _ He; exact (genv_var _ _ _ _ _ _ H He). Qed.

Lemma sem_true phi Gamma : vtm phi Gamma ttrue ttrue TBool.
Proof. intros rho s s' _ _; exact sty_true. Qed.

Lemma sem_false phi Gamma : vtm phi Gamma tfalse tfalse TBool.
Proof.
  intros rho s s' _ _; exists tfalse; repeat split; [now right | apply whs_refl..].
Qed.

Lemma tm_cl_tif rho s C u v1 v2 :
  tm_cl rho s (tif C u v1 v2)
  = tif (ty_subst (up s) (ty_dsubst (dval rho) C)) (tm_cl rho s u) (tm_cl rho s v1)
      (tm_cl rho s v2).
Proof. reflexivity. Qed.

Lemma sem_if phi Gamma C C' u u' v1 v1' v2 v2' :
  vctx phi Gamma -> vty phi (TBool :: Gamma) C C' -> vtm phi Gamma u u' TBool ->
  vtm phi Gamma v1 v1' (ty_subst1 ttrue C) -> vtm phi Gamma v2 v2' (ty_subst1 tfalse C) ->
  vtm phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C).
Proof.
  intros HG HC Hu H1 H2 rho s s' Hs He.
  assert (HCC := vty_refl_l phi (TBool :: Gamma) _ _ (conj HG (sem_bool _ _)) HC).
  assert (He0 := genv_refl_l _ _ _ _ _ HG Hs He).
  destruct (Hu _ _ _ Hs He) as (c & Hc & Hu1 & Hu2).
  assert (E : teq (ty_cl rho (scons (tm_cl rho s u) s) C) (ty_cl rho (scons c s) C)).
  { apply HCC; [exact Hs | split; [exact He0 |]].
    exists c; repeat split; [exact Hc | exact Hu1 | apply whs_refl]. }
  rewrite ty_cl_subst1; apply (teq_sty _ _ _ _ E); rewrite !tm_cl_tif.
  destruct Hc as [-> | ->].
  - eapply sty_expand_l; [eapply whsteps_trans; [apply whsteps_if, Hu1 | apply whs1, WH_if_true] |].
    eapply sty_expand_r; [eapply whsteps_trans; [apply whsteps_if, Hu2 | apply whs1, WH_if_true] |].
    assert (X := H1 _ _ _ Hs He); rewrite ty_cl_subst1 in X; exact X.
  - eapply sty_expand_l; [eapply whsteps_trans; [apply whsteps_if, Hu1 | apply whs1, WH_if_false] |].
    eapply sty_expand_r; [eapply whsteps_trans; [apply whsteps_if, Hu2 | apply whs1, WH_if_false] |].
    assert (X := H2 _ _ _ Hs He); rewrite ty_cl_subst1 in X; exact X.
Qed.

(** A valid term is related to what it reduces to. *)
Lemma vtm_red_r phi Gamma t u A :
  vtm phi Gamma t t A ->
  (forall rho s, scof phi rho -> whsteps (tm_cl rho s t) (tm_cl rho s u)) ->
  vtm phi Gamma t u A.
Proof.
  intros H Hr rho s s' Hs He; apply (sty_reduce_r _ _ _ _ (Hr _ _ Hs)), H; assumption.
Qed.

Lemma sem_if_true phi Gamma C v1 v2 :
  vtm phi Gamma (tif C ttrue v1 v2) (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
  vtm phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C).
Proof. intros H; apply vtm_red_r; [exact H |]; intros; apply whs1, WH_if_true. Qed.

Lemma sem_if_false phi Gamma C v1 v2 :
  vtm phi Gamma (tif C tfalse v1 v2) (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
  vtm phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C).
Proof. intros H; apply vtm_red_r; [exact H |]; intros; apply whs1, WH_if_false. Qed.

(** * Π types *)

Lemma sem_lam phi Gamma A B t t' :
  vtm phi (A :: Gamma) t t' B -> vtm phi Gamma (lam t) (lam t') (TPi A B).
Proof.
  intros H rho s s' Hs He; rewrite ty_cl_pi, !tm_cl_lam; apply sty_pi; intros u u' Hu.
  eapply sty_expand_l; [apply whs1, WH_app_beta |].
  eapply sty_expand_r; [apply whs1, WH_app_beta |].
  rewrite !tm_bd_cl_inst, bd_cl_inst; apply H; [exact Hs |].
  exact (genv_cons _ _ _ _ _ _ _ He Hu).
Qed.

Lemma sem_app phi Gamma A B t t' u u' :
  vtm phi Gamma t t' (TPi A B) -> vtm phi Gamma u u' A ->
  vtm phi Gamma (app t u) (app t' u') (ty_subst1 u B).
Proof.
  intros Ht Hu rho s s' Hs He; assert (X := Ht _ _ _ Hs He).
  rewrite ty_cl_pi, sty_pi in X; rewrite ty_cl_subst1, <- bd_cl_inst.
  exact (X _ _ (Hu _ _ _ Hs He)).
Qed.

Lemma sem_app_beta phi Gamma A B t u :
  vtm phi (A :: Gamma) t t B -> vtm phi Gamma u u A ->
  vtm phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B).
Proof.
  intros Ht Hu rho s s' Hs He; rewrite ty_cl_subst1, tm_cl_subst1.
  change (tm_cl rho s (app (lam t) u))
    with (app (lam (tm_subst (up s) (tm_dsubst (dval rho) t))) (tm_cl rho s u)).
  eapply sty_expand_l; [apply whs1, WH_app_beta |]; rewrite tm_bd_cl_inst.
  apply Ht; [exact Hs |]; exact (genv_cons _ _ _ _ _ _ _ He (Hu _ _ _ Hs He)).
Qed.

Lemma sem_lam_eta phi Gamma A B t :
  vtm phi Gamma t t (TPi A B) ->
  vtm phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B).
Proof.
  intros Ht rho s s' Hs He; assert (X := Ht _ _ _ Hs He).
  rewrite ty_cl_pi, sty_pi in X |- *; intros u u' Hu; rewrite tm_cl_lam.
  eapply sty_expand_r; [apply whs1, WH_app_beta |]; rewrite tm_bd_cl_inst.
  change (tm_cl rho (scons u' s') (app (tm_ren S t) (var 0)))
    with (app (tm_cl rho (scons u' s') (tm_ren S t)) u').
  rewrite tm_cl_ren_S; exact (X _ _ Hu).
Qed.

(** * Σ types *)

Lemma sem_pair phi Gamma A B u u' v v' :
  vctx phi Gamma -> vty phi (A :: Gamma) B B ->
  vtm phi Gamma u u' A -> vtm phi Gamma v v' (ty_subst1 u B) ->
  vtm phi Gamma (pair u v) (pair u' v') (TSigma A B).
Proof.
  intros HG HB Hu Hv rho s s' Hs He; rewrite ty_cl_sigma; apply sty_sigma; split.
  - eapply sty_expand_l; [apply whs1, WH_fst_beta |].
    eapply sty_expand_r; [apply whs1, WH_fst_beta |]; exact (Hu _ _ _ Hs He).
  - intros w Hw; apply (sty_reduce_r _ _ _ _ (whs1 _ _ (WH_fst_beta _ _))) in Hw.
    eapply sty_expand_l; [apply whs1, WH_snd_beta |].
    eapply sty_expand_r; [apply whs1, WH_snd_beta |].
    assert (X := Hv _ _ _ Hs He); rewrite ty_cl_subst1 in X; rewrite bd_cl_inst.
    apply (teq_sty _ _ _ _ (vty_family _ _ _ _ _ _ _ _ _ HB Hs
             (genv_refl_l _ _ _ _ _ HG Hs He) Hw)), X.
Qed.

Lemma sem_fst phi Gamma A B t t' :
  vtm phi Gamma t t' (TSigma A B) -> vtm phi Gamma (fst t) (fst t') A.
Proof.
  intros H rho s s' Hs He; assert (X := H _ _ _ Hs He).
  rewrite ty_cl_sigma, sty_sigma in X; exact (proj1 X).
Qed.

Lemma sem_snd phi Gamma A B t t' :
  vty phi Gamma (TSigma A B) (TSigma A B) -> vtm phi Gamma t t' (TSigma A B) ->
  vtm phi Gamma (snd t) (snd t') (ty_subst1 (fst t) B).
Proof.
  intros HS H rho s s' Hs He; assert (X := H _ _ _ Hs He).
  rewrite ty_cl_sigma, sty_sigma in X; destruct X as [X1 X2].
  assert (E := HS _ _ _ Hs He); rewrite !ty_cl_sigma in E; apply teq_sigma in E as [EA _].
  rewrite ty_cl_subst1, <- bd_cl_inst; apply X2.
  exact (sty_refl_l _ _ _ (teq_per _ _ EA) X1).
Qed.

Lemma sem_fst_beta phi Gamma A u v :
  vtm phi Gamma u u A -> vtm phi Gamma (fst (pair u v)) u A.
Proof.
  intros Hu rho s s' Hs He; eapply sty_expand_l; [apply whs1, WH_fst_beta |].
  exact (Hu _ _ _ Hs He).
Qed.

Lemma sem_snd_beta phi Gamma u v B :
  vtm phi Gamma v v B -> vtm phi Gamma (snd (pair u v)) v B.
Proof.
  intros Hv rho s s' Hs He; eapply sty_expand_l; [apply whs1, WH_snd_beta |].
  exact (Hv _ _ _ Hs He).
Qed.

Lemma sem_pair_eta phi Gamma A B t :
  vtm phi Gamma t t (TSigma A B) ->
  vtm phi Gamma t (pair (fst t) (snd t)) (TSigma A B).
Proof.
  intros H rho s s' Hs He; assert (X := H _ _ _ Hs He).
  rewrite ty_cl_sigma, sty_sigma in X |- *; destruct X as [X1 X2]; split.
  - eapply sty_expand_r; [apply whs1, WH_fst_beta |]; exact X1.
  - intros w Hw; eapply sty_expand_r; [apply whs1, WH_snd_beta |]; exact (X2 w Hw).
Qed.
