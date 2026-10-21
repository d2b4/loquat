(** The reducts of Kan composition in the model of [Model.v]: the
    decision of a cofibration at a point, the instances at a point of
    filling and of a family substituted with a term, and the steps from
    an application of the reduct of [com] in a Π type and from an
    endpoint of its reduct in a path type.

    Source: Written here, for the reducts of [com] in Π and path types,
    the right sides of the equations of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, MSCS 31, 2021, published version, §2.9
    (p. 446) and §2.10 (p. 447), which C1c's [Typing.v] defines.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelReduction,
    CartesianPiSigma.Induction, CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianPiSigma Require Export ModelReduction.
From Loquat.CartesianPiSigma Require Import Induction.
Import ListNotations.

(** * Cofibrations at a point *)

Lemma sat_dec sigma a : sat sigma a \/ ~ sat sigma a.
Proof.
  revert sigma; induction a as [r s | a IHa b IHb | a IHa]; intros sigma; simpl.
  - destruct (dim_eqb (dsubst sigma r) (dsubst sigma s)) eqn:E;
      [left; now apply dim_eqb_spec | right; intros H; apply dim_eqb_spec in H;
       rewrite H in E; discriminate].
  - destruct (IHa sigma), (IHb sigma); tauto.
  - apply IHa.
Qed.

(** * The instances of the reducts of [com] *)

Lemma tm_dsubst1_fill s A r a t b :
  tm_dsubst1 s (fill A r a t b) = com A r s a t b.
Proof.
  unfold fill, tm_dsubst1, tm_dshift; cbn [tm_dsubst].
  rewrite !ty_dsubst_comp, !tm_dsubst_comp.
  rewrite (ty_dsubst_ext A _ dvar), (tm_dsubst_ext t _ dvar),
    (tm_dsubst_ext b _ dvar) by (intros [|n]; reflexivity).
  rewrite ty_dsubst_id, !tm_dsubst_id.
  rewrite (csubst1_shift s a : csubst (dscons s dvar) (cshift a) = a).
  now destruct r.
Qed.

(** Applying the reduct of [com] in a Π type to [u]. *)
Lemma whstep_com_pi A B r r' a t b u :
  whstep (app (com_pi A B r r' a t b) u)
    (com (ty_subst1 (fill A r' cbot abort u) B) r r' a
       (app t (fill A r' cbot abort u)) (app b (coe A r' r u))).
Proof.
  assert (EA : ty_subst (dlift (scons u var)) (ty_ren S A) = A)
    by (rewrite ty_subst_ren; rewrite (ty_subst_ext _ _ var); [apply ty_subst_id | reflexivity]).
  assert (EF : tm_subst (dlift (scons u var))
                 (fill (ty_ren S A) r' cbot abort (var 0))
               = fill A r' cbot abort u)
    by (rewrite tm_subst_fill, EA; reflexivity).
  unfold com_pi; match goal with |- whstep (app (lam ?T) u) ?R =>
    replace R with (tm_subst1 u T); [apply WH_app_beta |] end.
  unfold tm_subst1, coe; cbn [tm_subst].
  rewrite ty_subst_comp, EF, !tm_subst_ren, EA.
  rewrite (tm_subst_ext t _ var), (tm_subst_ext b _ var) by reflexivity.
  rewrite !tm_subst_id; unfold ty_subst1; cbn [scons]; f_equal.
  apply ty_subst_ext; intros [|n]; [exact EF | reflexivity].
Qed.

(** The endpoints of the reduct of [com] in a path type, when its
    cofibration fails. *)
Lemma csubst_shift2 r' e a :
  csubst (dscons r' dvar) (csubst (dup (dscons e dvar)) (cshift (cshift a))) = a.
Proof.
  unfold cshift; rewrite !csubst_comp.
  rewrite (csubst_ext _ dvar); [apply csubst_id | reflexivity].
Qed.

Lemma dsubst_shift_dim e r : dsubst (dscons e dvar) (dshift_dim r) = r.
Proof. now destruct r. Qed.

Lemma whsteps_com_path0 A a0 a1 r r' a t b :
  ~ sat dvar a ->
  whsteps (papp (com_path A a0 a1 r r' a t b) d0) (tm_dsubst1 r' a0).
Proof.
  intros Ha; unfold com_path.
  eapply whs_step; [apply WH_path_beta |].
  unfold tm_dsubst1 at 1; cbn [tm_dsubst csubst dsubst].
  eapply whs_step; [apply WH_com_tube; right; left; reflexivity |].
  unfold tm_dsubst1; cbn [tm_dsubst csubst dsubst].
  rewrite dsubst_shift_dim, csubst_shift2; cbn [dup dscons dsubst dshift_dim].
  eapply whs_step; [apply WH_split_r; [exact Ha | left; reflexivity] |].
  eapply whs_step; [apply WH_split_l; reflexivity |].
  rewrite !tm_dsubst_comp; erewrite tm_dsubst_ext; [apply whs_refl |].
  intros [|n]; reflexivity.
Qed.

Lemma whsteps_com_path1 A a0 a1 r r' a t b :
  ~ sat dvar a ->
  whsteps (papp (com_path A a0 a1 r r' a t b) d1) (tm_dsubst1 r' a1).
Proof.
  intros Ha; unfold com_path.
  eapply whs_step; [apply WH_path_beta |].
  unfold tm_dsubst1 at 1; cbn [tm_dsubst csubst dsubst].
  eapply whs_step; [apply WH_com_tube; right; right; reflexivity |].
  unfold tm_dsubst1; cbn [tm_dsubst csubst dsubst].
  rewrite dsubst_shift_dim, csubst_shift2; cbn [dup dscons dsubst dshift_dim].
  eapply whs_step; [apply WH_split_r; [exact Ha | right; reflexivity] |].
  eapply whs_step; [apply WH_split_r; [discriminate | reflexivity] |].
  rewrite !tm_dsubst_comp; erewrite tm_dsubst_ext; [apply whs_refl |].
  intros [|n]; reflexivity.
Qed.

Lemma ty_dsubst1_pi r A B :
  ty_dsubst1 r (TPi A B) = TPi (ty_dsubst1 r A) (ty_dsubst1 r B).
Proof. reflexivity. Qed.

Lemma ty_dsubst1_sigma r A B :
  ty_dsubst1 r (TSigma A B) = TSigma (ty_dsubst1 r A) (ty_dsubst1 r B).
Proof. reflexivity. Qed.

Lemma line_inst r G B :
  ty_dsubst1 r (ty_subst1 G B) = ty_subst1 (tm_dsubst1 r G) (ty_dsubst1 r B).
Proof. apply ty_dsubst_subst1. Qed.

Lemma ty_dsubst1_path r A a0 a1 :
  ty_dsubst1 r (TPath A a0 a1)
  = TPath (ty_dsubst (dup (dscons r dvar)) A) (tm_dsubst1 r a0) (tm_dsubst1 r a1).
Proof. reflexivity. Qed.
