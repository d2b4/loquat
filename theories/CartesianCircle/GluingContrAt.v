(** The extension of a partial element of a contractible type at one
    environment, toward the Kan property of C3's gluing relation at
    Glue lines (GluingComAtLine.v's [glued_com_at] at [TGlue]): where
    the Kan property holds at the constant line of a type glued under
    an environment, [contr_extend] of a contraction glued to its value,
    and of a partial element glued to its value where its cofibration
    holds, is glued to the value of [contr_extend]
    ([glued_contr_extend_eval]); and the Kan property holds at every
    line of fibers, a Σ of [T] and paths in [B], where it holds at
    every substitution of dimensions in [T] and in [B]
    ([glued_com_at_hfiber]), part (l4c2b2) of
    docs/plans/c3-plainness.md. The fiber of a function glued at a Π
    type over a glued point is glued as a type to the fiber of its
    closure ([glued_ty_hfiber]), its parts renamed by
    GluingTypesRen.v, part (l4c2b3).

    Source: Written here, following C3's GluingFiber.v, whose
    [glued_contr_extend] proves the first in the glued judgments, and
    GluingEquiv.v, whose [gw_hfiber] glues fibers as types there, here
    at the level of values, as GluingFiberAt.v does for [glue_to_fiber],
    for [contr_extend_partial] of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (p. 442), and its [HFiber] (§2.7, p. 443).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingFiberAt,
    CartesianCircle.GluingComAtSigma, CartesianCircle.GluingComAtPath,
    CartesianCircle.GluingComAtCoe, CartesianCircle.GluingComAtPi,
    CartesianCircle.GluingTypesRen, CartesianCircle.EvalRen,
    CartesianCircle.EvalStage, CartesianCircle.FiberTyping,
    CartesianCircle.ComGlueLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingFiberAt.
From Loquat.CartesianCircle Require Import GluingComAtSigma GluingComAtPath GluingComAtCoe GluingComAtPi
  GluingTypesRen EvalRen EvalStage FiberTyping ComGlueLaws.
Import ListNotations.

(** * Extension of a partial element *)

(** [contr_extend] of a contraction glued to its value, and of an
    element glued to its value where [b] holds, is glued to its value
    where the Kan property holds at the constant line of [A]'s code:
    the composition from the contraction's centre along its paths to
    the element. *)
Lemma glued_contr_extend_eval s Delta A Ac c C b x X rho delta :
  erel rho rho -> shape_skel s = shape_skel (shape_of A) -> shape_skel s = shape_skel (shape_of Ac) ->
  glued_com_at (ty_dshift Ac) ->
  glued_ty s Delta A Ac rho delta ->
  (forall m, glued (shape_of (contractible A)) Delta (contractible A) c (eval m C rho delta)) ->
  has_ty [csubst delta b] Delta x A ->
  (forall m tau, entails [] (csubst tau (csubst delta b)) ->
     rglued s (dctx tau Delta) (ty_dsubst tau A) (tm_dsubst tau x) (eval m X rho delta tau)) ->
  forall n, glued s Delta A (contr_extend A c (csubst delta b) x) (eval n (contr_extend Ac C b X) rho delta).
Proof.
  intros Rr Hs Hsc IH GA Gc Hx Gx n.
  pose proof (glued_typed _ _ _ _ _ (Gc 0)) as Hc.
  pose proof (glued_ty_line_wf _ _ _ _ _ _ GA) as HA.
  pose proof (kan_ok_contr_extend _ _ _ _ _ _ HA Hc Hx) as Hk.
  unfold contr_extend, hcom; rewrite <- (ty_dsubst1_shift d1 A) at 1.
  refine (IH s Delta (ty_dshift A) rho delta d0 d1 b _ _ _ _ n _ _ Rr _ Hk _ _);
    [unfold ty_dshift; rewrite shape_skel_of_dsubst; assumption .. | | |].
  - apply (glued_ty_code_dsubst _ _ _ _ dshift _ _ (dcomp dshift delta));
      [intros i; unfold dcomp; deq |].
    rewrite <- dctx_dshift; exact (glued_ty_dsubst dshift _ _ _ _ _ _ GA).
  - (* the tube: the contraction's path to [x], at the line's variable *)
    assert (Hsn : has_ty [] Delta (snd c) (ty_subst1 (fst c)
      (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0)))))
      by exact (T_snd _ _ _ _ _ Hc).
    pose proof (glued_snd_eval (shape_of A) _ Delta A _ c C rho delta (fst c) Rr eq_refl Hc Hsn
      (E_refl _ _ _ _ (T_fst _ _ _ _ _ Hc)) Gc) as Gs.
    assert (Rr1 : erel (venv dshift rho) (venv dshift rho))
      by (apply erel_venv; [exact Rr | apply seq_refl]).
    assert (Hd1 : seq (dcomp (dup delta) dshift) (dcomp dshift delta))
      by (intros i; unfold dcomp; deq).
    pose proof (fun m => glued_eval_dsubst dshift _ _ _ _ _ _ _ _ _ m Rr Rr1 Hd1 (Gs m)) as Gs1.
    rewrite dctx_dshift in Gs1.
    intros m tau Hcb.
    assert (Hb0 : entails [] (csubst (dcomp tau dshift) (csubst delta b)))
      by (unfold cshift in Hcb; rewrite csubst_comp in Hcb; exact Hcb).
    (* [x] shifted, glued at every further stage, where [b] holds *)
    assert (Gxa : forall k, glued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (ty_dshift A))
      (tm_dsubst tau (tm_dshift x)) (vshift tau (eval k (tm_dshift X) (venv dshift rho) (dup delta)))).
    { intros k sigma.
      assert (Hb1 : entails [] (csubst (dcomp (dcomp sigma tau) dshift) (csubst delta b))).
      { pose proof (entails_subst _ _ Hb0 sigma) as H; rewrite csubst_comp in H.
        erewrite csubst_ext; [exact H |]; intros i; unfold dcomp; deq. }
      apply (proj2 (rglued_sim _ _ _ _ _ _
        (eval_dsubst_sim k X dshift (venv dshift rho) (dup delta) (dcomp sigma tau)))).
      refine (rglued_eqs _ _ _ _ _ _ _ _ _ (Gx k _ Hb1) _ _ _ _).
      - rewrite <- dctx_dshift, !dctx_comp; apply dctx_ext; intros i; unfold dcomp; deq.
      - unfold ty_dshift; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros i; unfold dcomp; deq.
      - unfold tm_dshift; rewrite !tm_dsubst_comp; apply tm_dsubst_ext; intros i; unfold dcomp; deq.
      - apply rrel_req, rrel_sym, (eval_restage k X rho delta dshift);
          [exact Rr | exact Rr1 | intros i; symmetry; apply Hd1]. }
    assert (Htu : has_ty [] (dctx tau (dshift_ctx Delta))
      (tm_dsubst tau (papp (app (tm_dshift (snd c)) (tm_dshift x)) (dvar 0))) (ty_dsubst tau (ty_dshift A))).
    { destruct Hk as (_ & Ht & _).
      exact (has_ty_cut _ _ _ _ (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ht tau) Hcb). }
    assert (HsA : shape_skel (shape_of (ty_dsubst tau (ty_dshift A))) = shape_skel s)
      by (unfold ty_dshift; rewrite !shape_skel_of_dsubst; congruence).
    (* the application and the path's elimination each take one step of fuel *)
    destruct m as [| [| k]]; [apply rglued_bot; assumption | cbn [eval]; apply rglued_bot; assumption |].
    cbn [eval tm_dsubst].
    pose proof (Gs1 k tau) as G1; cbn [ty_subst1 ty_subst ty_dsubst shape_of] in G1.
    rewrite ty_subst_ren, ty_subst_id in G1.
    assert (Hk1 : shape_skel (SPi (shape_of (ty_ren S A))
      (SPath (shape_of (ty_dshift (ty_ren S (ty_ren S A)))))) = shape_skel (SPi s (SPath s)))
      by (cbn [shape_skel]; unfold ty_dshift; rewrite shape_skel_of_dsubst, !shape_of_ren, Hs; reflexivity).
    apply (proj1 (rglued_skel _ _ _ _ _ _ Hk1)) in G1.
    pose proof (rglued_app _ _ _ _ _ _ _ _ _ k G1
      (vrel_shift _ _ _ _ (eval_reg _ _ _ _ Rr1) (seq_refl _)) (Gxa k)) as G2.
    cbn [ty_subst1 ty_subst] in G2.
    pose proof (rglued_path_elim _ _ _ _ _ _ _ G2 (dsubst tau (dvar 0)) (S k)) as G.
    assert (E : ty_dsubst1 (dsubst tau (dvar 0))
      (ty_subst (dlift (scons (tm_dsubst tau (tm_dshift x)) var))
        (ty_dsubst (dup tau) (ty_dsubst (dup dshift)
          (ty_subst (dlift (up (scons (fst c) var))) (ty_dshift (ty_ren S (ty_ren S A)))))))
      = ty_dsubst tau (ty_dshift A)).
    { unfold ty_dshift; rewrite !ty_dsubst_ren, !ty_subst_ren, !ty_dsubst_subst, ty_subst_comp.
      cbn; rewrite ty_subst_id; unfold ty_dsubst1; rewrite !ty_dsubst_comp.
      apply ty_dsubst_ext; intros i; unfold dcomp; deq. }
    rewrite E in G; exact G.
  - (* the base: the contraction's centre *)
    intros m; cbn [dsubst]; rewrite ty_dsubst1_shift; intros sigma.
    exact (proj2 (rglued_skel _ _ _ _ _ _ Hs)
      (glued_fst_eval (shape_of A) _ Delta A _ c C rho delta eq_refl Gc m sigma)).
Qed.

(** * Lines of fibers *)

(** The Kan property at the fibers of a function, from the property at
    the substitutions of dimensions in its domain and codomain: the
    rule at Σ lines, and at path lines in [B] at the family. *)
Lemma glued_com_at_hfiber T B f v :
  (forall sigma, glued_com_at (ty_dsubst sigma T)) -> (forall sigma, glued_com_at (ty_dsubst sigma B)) ->
  forall sigma, glued_com_at (ty_dsubst sigma (hfiber T B f v)).
Proof.
  intros HT HB sigma; rewrite ty_dsubst_hfiber; unfold hfiber.
  apply glued_com_at_sigma; [exact (HT sigma) | rewrite ty_dsubst_comp; apply HT | intros u].
  unfold ty_subst1; cbn [ty_subst]; apply glued_com_at_path.
  unfold ty_dshift; rewrite ty_dsubst_ren, ty_subst_ren, ty_subst_id, !ty_dsubst_comp; apply HB.
Qed.

(** The fiber of a function glued at a Π type over a glued point, glued
    as a type to the fiber of the closures: its family at an argument,
    after a renaming, is the path type from the function's value to the
    renamed point, its line [B] renamed. *)
Lemma glued_ty_hfiber s1 s2 Delta T B f v Tc Bc F V rho delta :
  shape_skel s1 = shape_skel (shape_of T) -> shape_skel s2 = shape_skel (shape_of B) ->
  glued_ty s1 Delta T Tc rho delta -> glued_ty s2 Delta B Bc rho delta ->
  wf_ty [] Delta (hfiber T B f v) ->
  (forall m, glued (SPi s1 s2) Delta (TPi T (ty_ren S B)) f (eval m F rho delta)) ->
  (forall m, glued s2 Delta B v (eval m V rho delta)) ->
  glued_ty (SSigma s1 (SPath s2)) Delta (hfiber T B f v) (hfiber Tc Bc F V) rho delta.
Proof.
  intros Hs1 Hs2 GT GB HW Gf Gv.
  pose proof (proj1 GT) as Rr.
  split; [exact Rr |]; intros sigma.
  assert (HWs : wf_ty [] (dctx sigma Delta) (ty_dsubst sigma (hfiber T B f v)))
    by exact (proj1 (proj2 judg_dsubst) _ _ _ HW sigma).
  rewrite ty_dsubst_hfiber in HWs |- *; unfold hfiber in HWs |- *; cbn [rglued_ty].
  split; [exact HWs |]; intros xi Delta' Hxi HD.
  pose proof (glued_ty_ren xi _ _ _ _ _ _ _ Hxi HD (glued_ty_dsubst sigma _ _ _ _ _ _ GT)) as GTs.
  pose proof (glued_ty_ren xi _ _ _ _ _ _ _ Hxi HD (glued_ty_dsubst sigma _ _ _ _ _ _ GB)) as GBs.
  split; [exact (glued_ty_base _ _ _ _ _ _ GTs) |].
  intros b x Hx Hb.
  (* the family at [b]: paths in [B] from [f b] to [v] *)
  assert (HWr : wf_ty [] Delta' (ty_ren xi (TSigma (ty_dsubst sigma T)
    (TPath (ty_dshift (ty_ren S (ty_dsubst sigma B))) (app (tm_ren S (tm_dsubst sigma f)) (var 0))
      (tm_ren S (tm_dsubst sigma v)))))) by exact (proj1 (proj2 judg_ren) _ _ _ HWs _ _ Hxi HD).
  cbn [ty_ren] in HWr; destruct (wf_sigma_inv _ _ _ _ HWr) as [_ HWf].
  pose proof (wf_ty_subst1 _ _ _ _ _ HD HWf (glued_typed _ _ _ _ _ Hb)) as HWb.
  assert (E : ty_subst1 b (ty_ren (up_ren xi) (TPath (ty_dshift (ty_ren S (ty_dsubst sigma B)))
    (app (tm_ren S (tm_dsubst sigma f)) (var 0)) (tm_ren S (tm_dsubst sigma v))))
    = TPath (ty_dshift (ty_ren xi (ty_dsubst sigma B))) (app (tm_ren xi (tm_dsubst sigma f)) b)
        (tm_ren xi (tm_dsubst sigma v))).
  { unfold ty_subst1, ty_dshift; cbn [ty_ren ty_subst tm_ren tm_subst].
    assert (Ev : forall t, tm_subst (fun k => var (xi k)) t = tm_ren xi t)
      by (intros t; rewrite <- (proj2 subst_id_all t) at 2; rewrite tm_ren_subst; reflexivity).
    f_equal; [rewrite ty_dsubst_ren, ty_ren_comp, ty_subst_ren; cbn;
              rewrite ty_subst_var_ren, ty_dsubst_ren; reflexivity | ..];
      rewrite !tm_ren_comp, !tm_subst_ren; cbn; rewrite Ev; reflexivity. }
  rewrite E; split; [rewrite <- E; exact HWb |]; clear HWs HWr HWf HWb E.
  set (E' := econs x (renv xi (venv sigma rho))).
  assert (RE : erel E' E')
    by (apply erel_econs; [exact Hx | apply erel_renv, erel_venv; [exact Rr | apply seq_refl]]).
  assert (HsB : forall tau, shape_skel (shape_of (ty_dsubst tau (ty_ren xi (ty_dsubst sigma B)))) = shape_skel s2)
    by (intros tau; rewrite shape_skel_of_dsubst, shape_of_ren, shape_skel_of_dsubst; congruence).
  split; [| split].
  - intros r; rewrite ty_dsubst1_shift; apply glued_ty_base.
    apply (glued_ty_code_dsubst _ _ _ _ dshift _ _ (dcomp sigma delta)); [intros i; reflexivity |].
    exact (glued_ty_code_shift _ _ _ _ _ _ x (erel_renv _ _ _ (erel_venv _ _ _ _ Rr (seq_refl _))) Hx GBs).
  - (* [f b], by the application of the weakened function to the variable *)
    assert (Ha : forall m, glued s1 Delta' (ty_ren xi (ty_dsubst sigma T)) b
      (eval m (var 0) E' (dcomp sigma delta))).
    { intros m tau; destruct (eval_var_cases m 0 E' (dcomp sigma delta) tau) as [-> | ->];
        [| exact (Hb tau)].
      apply rglued_bot; [| exact (rglued_typed _ _ _ _ _ (Hb tau))].
      rewrite shape_skel_of_dsubst, shape_of_ren, shape_skel_of_dsubst; congruence. }
    assert (EB : ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma (ty_ren S B)))
      = ty_dsubst1 d0 (ty_dshift (ty_ren xi (ty_dsubst sigma B)))).
    { rewrite ty_dsubst1_shift, ty_dsubst_ren, ty_ren_comp; unfold ty_subst1.
      rewrite ty_subst_ren; apply ty_subst_var_ren. }
    intros [| m].
    + pose proof (glued_pi_base_at _ _ _ _ _ _ _ _ _ sigma xi _ _ _ _ 0 Rr (Gf 0) Hxi HD Hx (Ha 0)) as G.
      rewrite EB in G; intros tau; apply rglued_bot;
        [rewrite ty_dsubst1_shift; apply HsB | exact (rglued_typed _ _ _ _ _ (G tau))].
    + pose proof (glued_pi_base_at _ _ _ _ _ _ _ _ _ sigma xi _ _ _ _ m Rr (Gf m) Hxi HD Hx (Ha m)) as G.
      rewrite EB in G; exact G.
  - (* [v], renamed and weakened past the point *)
    intros n tau; rewrite ty_dsubst1_shift.
    apply (proj2 (rglued_sim _ _ _ _ _ _ (eval_ren_sim n V S E' _ tau))).
    refine (rglued_req _ _ _ _ _ _ _ (glued_ren xi _ _ _ _ _ _ Hxi HD (glued_dsubst sigma _ _ _ _ _ (Gv n)) tau)).
    eapply req_trans; [apply req_sym, eval_vren |].
    apply req_ren, rrel_req, rrel_sym, (eval_nat n V rho delta sigma Rr tau tau (seq_refl _)).
Qed.
