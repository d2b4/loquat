(** The reducts of Kan composition in C2's model (Model.v): the
    steps from an application of the reduct of [com] in a Π type and
    from an endpoint of its reduct in a path type, as C1c's, and, for
    the reduct in Glue types, the steps of its parts: the extension of
    a partial element of a contractible type where its cofibration
    holds, [unglue] of a term that reduces to a [glue], and the base of
    weak glue where the second cofibration of its system holds.

    Source: Written here, following C1c's ModelReducts.v
    (CartesianPiSigma), for the reducts of [com] in Π and path types,
    the right sides of the equations of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, MSCS 31, 2021, published version, §2.9
    (p. 446) and §2.10 (p. 447), and for the parts of the reduct in
    Glue types, [contr_extend_partial] (§2.7, p. 442) and weak glue
    (§2.11, p. 448), which C2's [ComGlue.v] defines.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.ModelExpand, CartesianGlue.Induction,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export ModelExpand.
From Loquat.CartesianGlue Require Import Induction.
Import ListNotations.

(** * The instances of the reducts of [com] *)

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

(** * The parts of the reduct in Glue types *)

(** Where its cofibration holds, the extension of a partial element
    [x] of a contractible type is the end of the path from the centre
    to [x] that the contraction gives. *)
Lemma whstep_contr_extend A c b x :
  sat dvar b -> whstep (contr_extend A c b x) (papp (app (snd c) x) d1).
Proof.
  intros Hb; unfold contr_extend, hcom.
  match goal with |- whstep ?L ?R =>
    replace R with (tm_dsubst1 d1 (papp (app (tm_dshift (snd c)) (tm_dshift x)) (dvar 0)))
  end; [apply WH_com_tube, Hb |].
  unfold tm_dsubst1 at 1; cbn [tm_dsubst dsubst dscons].
  fold (tm_dsubst1 d1 (tm_dshift (snd c))) (tm_dsubst1 d1 (tm_dshift x)).
  now rewrite !tm_dsubst1_shift.
Qed.

(** [unglue] off its cofibration of a term that reduces to a [glue] off
    its own reduces to the [glue]'s base. *)
Lemma whsteps_unglue_glue_red a f g u :
  ~ sat dvar a -> glue_red g u -> whsteps (unglue a f g) u.
Proof.
  intros Ha (a' & t0 & Ha' & H).
  apply (whsteps_trans _ _ _ (whsteps_unglue _ _ _ _ Ha H)).
  exact (whs_step _ _ _ (WH_unglue_beta _ _ _ _ _ Ha Ha') (whs_refl _)).
Qed.

(** Where the first cofibration of its system fails and the second
    holds, the base of weak glue is the [unglue] of the second part. *)
Lemma whsteps_wglue_base B a c p f g b :
  ~ sat dvar a -> sat dvar c ->
  whsteps (hcom B d1 d0 (cor a c) (tsplit (cshift a) p (cshift c) (tm_dshift (unglue a f g))) b)
    (unglue a f g).
Proof.
  intros Ha Hc; unfold hcom.
  eapply whs_step; [apply WH_com_tube; right; exact Hc |].
  unfold tm_dsubst1; cbn [tm_dsubst].
  fold (csubst1 d0 (cshift a)) (csubst1 d0 (cshift c)); rewrite !csubst1_shift.
  fold (tm_dsubst1 d0 (tm_dshift (unglue a f g))); rewrite tm_dsubst1_shift.
  exact (whs_step _ _ _ (WH_split_r _ _ _ _ Ha Hc) (whs_refl _)).
Qed.
