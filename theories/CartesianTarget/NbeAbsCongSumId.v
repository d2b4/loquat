(** Derivations moved to another left closure in C5's completeness
    model at sums and identity types: [amov] (NbeAbsCong.v) at a sum
    from its summands', and at an identity type from its line's and
    the path type's that its relation reads, with endpoints computing
    cofinally, all under every renaming and shift. The relations at
    both read the left side's reflections, and at an identity type its
    endpoints, so each is rebuilt at the moved closure. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following NbeAbsCong.v's [amov_sigma] and
    [amov_path] (after C4's NbeAbsCong.v, CartesianUniverses, whose
    header gives the sources), for C5's [teq_sum] and [teq_id]
    (NbePer.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export NbeAbsCong.
From Loquat.CartesianTarget Require Import NbePerLeft.

(** * Sums *)

(** A sum, its summands under every renaming and shift, where its
    relation reads them and their reflections. *)
Lemma amov_sum l X1 X2 B1 B2 E rho delta : cereg E -> cereg rho ->
  (forall xi sigma, amov l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta)
                      B1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
  (forall xi sigma, amov l X2 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta)
                      B2 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
  amov l (TSum X1 X2) E delta (TSum B1 B2) rho delta.
Proof.
  intros GE Gr HX1 HX2.
  enough (K : forall A r d Y rY dY R, teq l A r d Y rY dY R -> A = TSum B1 B2 -> r = rho -> d = delta ->
            cereg rY -> teq l (TSum X1 X2) E delta Y rY dY R)
    by (intros Y rY dY R GY D; exact (K _ _ _ _ _ _ _ D eq_refl eq_refl eq_refl GY)).
  intros A r d Y rY dY R D; unfold teq in D; induction D; intros HA Hr Hd GY; try discriminate HA.
  - injection HA as -> ->; subst.
    refine (teq_relabel l (TSum B1 B2) rho _ E delta _ _ _ R _ Gr GE GY _ _).
    + apply (teq_sum _ _ _ _ _ _ _ _ _ _ RA RB); assumption.
    + apply (teq_sum _ _ _ _ _ _ _ _ _ _ RA RB); [| | apply releq_refl | |].
      * intros xi sigma; apply HX1; [reg | apply H].
      * intros xi sigma; apply HX2; [reg | apply H1].
      * intros xi sigma e' He; apply (creflect_rel_lvl l); [reg | reg | exact He |].
        apply HX1; [reg | apply H].
      * intros xi sigma e' He; apply (creflect_rel_lvl l); [reg | reg | exact He |].
        apply HX2; [reg | apply H1].
  - apply teq_glue_r; [exact I | exact H0 |]; apply IHD; assumption.
  - apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact I | exact H0 | | exact H3 | exact H5 | exact H7].
    intros A1 d1 Hc; apply H2; [exact Hc | exact HA | exact Hr | exact Hd | reg].
Qed.

(** * Identity types *)

(** An identity type, its line and the path type its relation reads
    under every renaming and shift, with endpoints computing cofinally
    there. *)
Lemma amov_ident l X1 x0 x1 B1 b0 b1 E rho delta : cereg E -> cereg rho ->
  (forall xi sigma, amov l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta)
                      B1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
  (forall xi sigma, amov l (TPath (ty_dshift X1) x0 x1) (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta)
                      (TPath (ty_dshift B1) b0 b1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
  (forall xi sigma, ccof (ceval x0 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta))
                      (ceval b0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))) ->
  (forall xi sigma, ccof (ceval x1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta))
                      (ceval b1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))) ->
  amov l (TId X1 x0 x1) E delta (TId B1 b0 b1) rho delta.
Proof.
  intros GE Gr HX1 HXP C0 C1.
  enough (K : forall A r d Y rY dY R, teq l A r d Y rY dY R -> A = TId B1 b0 b1 -> r = rho -> d = delta ->
            cereg rY -> teq l (TId X1 x0 x1) E delta Y rY dY R)
    by (intros Y rY dY R GY D; exact (K _ _ _ _ _ _ _ D eq_refl eq_refl eq_refl GY)).
  intros A r d Y rY dY R D; unfold teq in D; induction D; intros HA Hr Hd GY; try discriminate HA.
  - injection HA as -> -> ->; subst.
    refine (teq_relabel l (TId B1 b0 b1) rho _ E delta _ _ _ R _ Gr GE GY _ _).
    + apply (teq_id _ _ _ _ _ _ _ _ _ _ _ _ RA RP); assumption.
    + apply (teq_id _ _ _ _ _ _ _ _ _ _ _ _ RA RP); [| | apply releq_refl | | |].
      * intros xi sigma; apply HX1; [reg | apply H].
      * intros xi sigma; apply HXP; [reg | apply H1].
      * intros xi sigma.
        refine (teq_ccofx l _ _ _ _ _ _ _ (H xi sigma) _ _ _ _ _ _ (H4 xi sigma)
                  (ccof_sym _ _ (C0 xi sigma)) (ccof_refl _) _ _);
          [reg | reg | apply creg_eval; reg | apply creg_eval; reg].
      * intros xi sigma.
        refine (teq_ccofx l _ _ _ _ _ _ _ (H xi sigma) _ _ _ _ _ _ (H5 xi sigma)
                  (ccof_sym _ _ (C1 xi sigma)) (ccof_refl _) _ _);
          [reg | reg | apply creg_eval; reg | apply creg_eval; reg].
      * intros xi sigma e' He; apply (creflect_rel_lvl l); [reg | reg | exact He |].
        apply HX1; [reg | apply H].
  - apply teq_glue_r; [exact I | exact H0 |]; apply IHD; assumption.
  - apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact I | exact H0 | | exact H3 | exact H5 | exact H7].
    intros A1 d1 Hc; apply H2; [exact Hc | exact HA | exact Hr | exact Hd | reg].
Qed.
