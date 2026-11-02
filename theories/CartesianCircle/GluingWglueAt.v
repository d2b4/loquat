(** The weak glue at one environment, toward the Kan property of C3's
    gluing relation at Glue lines (GluingComAtLine.v's [glued_com_at]
    at [TGlue]): where the Kan property holds at the constant line of
    a Glue type's base [B], the composition in [B] that adjusts a base
    by the path of a fiber is glued to its value
    ([glued_wglue_hcom]), and the weak glue of a fiber, a base and a
    partial element, each glued to its value where its cofibration
    holds, is glued to the value of [wglue] ([glued_wglue_eval]), its
    partial elements glued at their stages by GluingPartialAt.v. Part
    (l4c2b4a) of docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingFiber.v, whose
    [glued_wglue] proves the weak glue glued in the glued judgments,
    here at the level of values, as GluingFiberAt.v does for
    [glue_to_fiber], for the [wglue] of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.11 (p. 448).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingPartialAt,
    CartesianCircle.GluingComAtSigma, CartesianCircle.GluingComAtPath,
    CartesianCircle.GluingComAtCoe, CartesianCircle.WeakGlueTyping,
    CartesianCircle.FiberTyping, CartesianCircle.ComGlueLaws,
    CartesianCircle.EvalStageExt, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianCircle Require Export GluingPartialAt.
From Loquat.CartesianCircle Require Import GluingComAtSigma GluingComAtPath GluingComAtCoe
  WeakGlueTyping FiberTyping ComGlueLaws EvalStageExt.
Import ListNotations.

(** * The weak glue *)

(** The composition in [B] that adjusts the base by the fibers' paths,
    where the Kan property holds at the constant line of [B]. *)
Lemma glued_wglue_hcom c0 s1 s2 Delta ac T f B Tc Fc Bc h H b Bb cc g G rho delta n :
  erel rho rho ->
  shape_skel s1 = shape_skel (shape_of T) -> shape_skel s2 = shape_skel (shape_of B) ->
  shape_skel s2 = shape_skel (shape_of Bc) ->
  glued_com_at (ty_dshift Bc) ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue (csubst delta ac) T f B) (TGlue ac Tc Fc Bc) rho delta ->
  has_ty [csubst delta ac] Delta h (hfiber T B (equiv_fun f) b) ->
  has_ty [] Delta b B ->
  has_ty [csubst delta cc] Delta g (TGlue (csubst delta ac) T f B) ->
  tm_eq [csubst delta cc] Delta (unglue (csubst delta ac) f g) b B ->
  tm_eq [csubst delta cc; csubst delta ac] Delta h (glue_to_fiber (csubst delta ac) f g)
    (hfiber T B (equiv_fun f) b) ->
  (forall m tau, entails [] (csubst tau (csubst delta ac)) ->
     rglued (SSigma s1 (SPath s2)) (dctx tau Delta) (ty_dsubst tau (hfiber T B (equiv_fun f) b))
       (tm_dsubst tau h) (eval m H rho delta tau)) ->
  (forall m, glued s2 Delta B b (eval m Bb rho delta)) ->
  (forall m tau, entails [] (csubst tau (csubst delta cc)) ->
     rglued (SGlue c0 s1 s2) (dctx tau Delta) (ty_dsubst tau (TGlue (csubst delta ac) T f B))
       (tm_dsubst tau g) (eval m G rho delta tau)) ->
  glued s2 Delta B
    (hcom B d1 d0 (cor (csubst delta ac) (csubst delta cc))
       (tsplit (cshift (csubst delta ac)) (papp (tm_dshift (snd h)) (dvar 0))
          (cshift (csubst delta cc)) (tm_dshift (unglue (csubst delta ac) f g))) b)
    (eval n (hcom Bc d1 d0 (cor ac cc)
       (tsplit (cshift ac) (papp (tm_dshift (snd H)) (dvar 0)) (cshift cc) (tm_dshift (unglue ac Fc G))) Bb)
       rho delta).
Proof.
  intros Rr Hs1 Hs2 Hs2c IHB GL Hh Hb Hg Ev Eh Gh Gb Gg.
  pose proof (glued_ty_line_wf _ _ _ _ _ _ GL) as HG.
  pose proof (kan_ok_wglue _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh) as Hk.
  unfold hcom; rewrite <- (ty_dsubst1_shift d0 B) at 1.
  refine (IHB s2 Delta (ty_dshift B) rho delta d1 d0 (cor ac cc) _ b _ Bb n _ _ Rr _ Hk _ _);
    [unfold ty_dshift; rewrite shape_skel_of_dsubst; assumption .. | | |].
  - apply (glued_ty_code_dsubst _ _ _ _ dshift _ _ (dcomp dshift delta));
      [intros i; unfold dcomp; deq |].
    rewrite <- dctx_dshift.
    exact (glued_ty_dsubst dshift _ _ _ _ _ _ (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ GL)).
  - (* the tube: the fiber's path where [a] holds, the [unglue] where [c] holds *)
    intros m tau Hc.
    assert (HPc : forall x t0 t', entails [] (csubst t0 (csubst delta x)) ->
      entails [] (csubst (dcomp t' t0) (csubst delta x)))
      by (intros x t0 t' Ht; pose proof (entails_subst _ _ Ht t') as H'; rewrite csubst_comp in H';
          exact H').
    assert (Eca : forall x, csubst tau (cshift (csubst delta x)) = csubst (dcomp tau (dup delta)) (cshift x))
      by (intros x; unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros i; unfold dcomp; deq).
    assert (Hca : forall x, entails [] (csubst tau (cshift (csubst delta x))) ->
      entails [] (csubst (dcomp tau dshift) (csubst delta x)))
      by (intros x Hx; unfold cshift in Hx; rewrite csubst_comp in Hx; exact Hx).
    assert (Htu : has_ty [] (dctx tau (dshift_ctx Delta)) (tm_dsubst tau
      (tsplit (cshift (csubst delta ac)) (papp (tm_dshift (snd h)) (dvar 0))
        (cshift (csubst delta cc)) (tm_dshift (unglue (csubst delta ac) f g)))) (ty_dsubst tau (ty_dshift B)))
      by (destruct Hk as (_ & Ht & _);
          exact (has_ty_cut _ _ _ _ (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ht tau) Hc)).
    assert (HsB : shape_skel s2 = shape_skel (shape_of (ty_dsubst tau (ty_dshift B))))
      by (unfold ty_dshift; rewrite !shape_skel_of_dsubst; exact Hs2).
    destruct m as [| m]; [apply rglued_bot; [symmetry; exact HsB | exact Htu] |].
    cbn [eval]; cbn [tm_dsubst] in Htu |- *.
    destruct (decide [] (csubst (dcomp tau (dup delta)) (cshift ac))) eqn:Ed.
    + rewrite <- Eca in Ed.
      apply (rglued_split_l _ _ _ _ _ _ _ _ HsB Htu (decide_sound _ _ Ed)).
      apply (rglued_path_tube_at (fun tau => entails [] (csubst tau (csubst delta ac))) s2 Delta B
        (app (equiv_fun f) (fst h)) b); [exact Rr | exact Hs2 | | exact (Hca _ (decide_sound _ _ Ed))].
      intros k sigma Hsg; rewrite <- hfiber_path_ty.
      refine (rglued_snd_at _ s1 (SPath s2) Delta T _ h H rho delta (HPc ac) Rr _ Gh k sigma Hsg).
      cbn [shape_of shape_skel]; unfold ty_dshift; rewrite shape_skel_of_dsubst, shape_of_ren, Hs2;
        reflexivity.
    + assert (Hcc : entails [] (csubst tau (cshift (csubst delta cc)))).
      { pose proof (decide_complete _ _ Hc) as D; unfold cshift in D; cbn [csubst] in D.
        destruct (decide_nil_or _ _ D) as [D1 | D2]; [| exact (decide_sound _ _ D2)].
        rewrite <- Eca in Ed; unfold cshift in Ed; congruence. }
      apply (rglued_split_r _ _ _ _ _ _ _ _ HsB Htu Hcc).
      apply (rglued_dshift_at (fun tau => entails [] (csubst tau (csubst delta cc))));
        [exact Rr | | exact (Hca _ Hcc)].
      exact (rglued_unglue_eval_at _ c0 s1 s2 Delta _ T f B ac Tc Fc Bc rho delta g G (HPc cc) Rr Hs1 Hs2
        GL Gg).
  - intros m; cbn [dsubst]; rewrite ty_dsubst1_shift; exact (Gb m).
Qed.

(** The weak glue, glued to its value: where the cofibration holds,
    the fiber's first component, elsewhere the adjusted base. *)
Lemma glued_wglue_eval c0 s1 s2 Delta ac T f B Tc Fc Bc h H b Bb cc g G rho delta :
  erel rho rho ->
  shape_skel s1 = shape_skel (shape_of T) -> shape_skel s2 = shape_skel (shape_of B) ->
  shape_skel s2 = shape_skel (shape_of Bc) ->
  glued_com_at (ty_dshift Bc) ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue (csubst delta ac) T f B) (TGlue ac Tc Fc Bc) rho delta ->
  has_ty [csubst delta ac] Delta h (hfiber T B (equiv_fun f) b) ->
  has_ty [] Delta b B ->
  has_ty [csubst delta cc] Delta g (TGlue (csubst delta ac) T f B) ->
  tm_eq [csubst delta cc] Delta (unglue (csubst delta ac) f g) b B ->
  tm_eq [csubst delta cc; csubst delta ac] Delta h (glue_to_fiber (csubst delta ac) f g)
    (hfiber T B (equiv_fun f) b) ->
  (forall m tau, entails [] (csubst tau (csubst delta ac)) ->
     rglued (SSigma s1 (SPath s2)) (dctx tau Delta) (ty_dsubst tau (hfiber T B (equiv_fun f) b))
       (tm_dsubst tau h) (eval m H rho delta tau)) ->
  (forall m, glued s2 Delta B b (eval m Bb rho delta)) ->
  (forall m tau, entails [] (csubst tau (csubst delta cc)) ->
     rglued (SGlue c0 s1 s2) (dctx tau Delta) (ty_dsubst tau (TGlue (csubst delta ac) T f B))
       (tm_dsubst tau g) (eval m G rho delta tau)) ->
  forall n, glued (SGlue c0 s1 s2) Delta (TGlue (csubst delta ac) T f B)
    (wglue (csubst delta ac) f B h b (csubst delta cc) g) (eval n (wglue ac Fc Bc H Bb cc G) rho delta).
Proof.
  intros Rr Hs1 Hs2 Hs2c IHB GL Hh Hb Hg Ev Eh Gh Gb Gg n sigma.
  pose proof (glued_ty_line_wf _ _ _ _ _ _ GL) as HG.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _
    (has_ty_wglue _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh) sigma) as Hws.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _
    (wglue_fun_eq _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh) sigma) as Efs.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ (T_fst _ _ _ _ _ Hh) sigma) as Hfs.
  unfold wglue in Hws |- *; unfold hcom in Efs |- *.
  cbn [ty_dsubst tm_dsubst map] in Hws, Efs, Hfs |- *.
  pose proof (has_ty_wf_ty _ _ _ _ Hws) as HWs.
  destruct n as [| n].
  { apply rglued_bot; [cbn [shape_skel shape_of]; now rewrite !shape_skel_of_dsubst, Hs1, Hs2 | exact Hws]. }
  cbn [eval rglued]; split; [exact Hws |].
  replace (decide [] (csubst (dcomp sigma delta) ac)) with (decide [] (csubst sigma (csubst delta ac)))
    by (rewrite csubst_comp; reflexivity).
  destruct (decide [] (csubst sigma (csubst delta ac))) eqn:Ed.
  - (* where [a] holds, the fiber's first component *)
    assert (Ha : entails [] (csubst sigma (csubst delta ac)))
      by exact (decide_sound _ _ Ed).
    pose proof (TE_glue_face _ _ _ _ _ _ HWs Ha) as HT.
    pose proof (E_glue_face _ _ _ _ _ _ _ _ Hws Ha) as E.
    assert (HsT : shape_skel s1 = shape_skel (shape_of (ty_dsubst sigma T)))
      by (rewrite shape_skel_of_dsubst; exact Hs1).
    destruct n as [| n]; [exact (rglued_bot _ _ _ _ (eq_sym HsT) (T_conv _ _ _ _ _ Hws HT)) |].
    pose proof (proj1 (proj2 (Gh n sigma Ha))) as G1.
    refine (rglued_tm_eq _ _ _ _ _ _ HsT G1 (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ E HT))
      (T_conv _ _ _ _ _ Hws HT)).
  - (* elsewhere its [unglue] is the composition *)
    pose proof (glued_wglue_hcom c0 s1 s2 Delta ac T f B Tc Fc Bc h H b Bb cc g G rho delta n Rr Hs1
      Hs2 Hs2c IHB GL Hh Hb Hg Ev Eh Gh Gb Gg sigma) as GK.
    unfold hcom in GK; cbn [ty_dsubst tm_dsubst map] in GK.
    pose proof (rglued_typed _ _ _ _ _ GK) as HK.
    pose proof (E_unglue_beta _ _ _ _ _ _ _ _ HWs HK Hfs Efs) as Eb.
    assert (HsB : shape_skel s2 = shape_skel (shape_of (ty_dsubst sigma B)))
      by (rewrite shape_skel_of_dsubst; exact Hs2).
    exact (rglued_tm_eq _ _ _ _ _ _ HsB GK
      (E_sym _ _ _ _ _ Eb) (proj1 (tm_eq_has_ty _ _ _ _ _ Eb))).
Qed.
