(** The fibers of C3's Glue types at one environment, toward the Kan
    property of the gluing relation at Glue lines (GluingComAtLine.v's
    [glued_com_at] at [TGlue]): where the cofibration holds, at each
    stage where a property closed under further stages holds,
    [glue_to_fiber] of an element glued at a glued Glue line is glued
    in the fiber of the equivalence over a point equal to its
    [unglue], to the value of [glue_to_fiber] ([rglued_glue_to_fiber_eval]),
    its path constant at the [unglue], glued by GluingReflectionLaws.v's
    [rglued_unglue_at]; and the second component of a glued
    equivalence, applied to a glued point, is glued in the
    contractions of the fiber over it ([glued_equiv_contr_eval]).
    Part (l4c2b1) of docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingFiber.v, whose
    [glued_glue_to_fiber] and [glued_equiv_contr] prove these in the
    glued judgments, here at the level of values, as GluingComAtPi.v
    does for Π lines, for the steps of the Kan operation of Glue types
    of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.7
    (p. 443) and §2.11 ([glue_to_fiber], p. 448).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtUnglue,
    CartesianCircle.GluingComAtSigma, CartesianCircle.GluingComAtPath,
    CartesianCircle.GluingComAtCoe, CartesianCircle.FiberTyping,
    CartesianCircle.ComGlueLaws, CartesianCircle.GluingReflectionLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComAtUnglue.
From Loquat.CartesianCircle Require Import GluingComAtSigma GluingComAtPath GluingComAtCoe
  FiberTyping ComGlueLaws GluingReflectionLaws.
Import ListNotations.

(** * The fiber of an element of a Glue type *)

(** Where [c] holds, an element [u] of a Glue type glued at [T] and a
    constant path at its [unglue] glued as a path make
    [glue_to_fiber c f u] glued in the fiber over a point [v] equal to
    the [unglue]. *)
Lemma rglued_glue_to_fiber_at s1 s2 G c T1 f B u v p w :
  shape_skel s1 = shape_skel (shape_of T1) -> shape_skel s2 = shape_skel (shape_of B) ->
  wf_ty [] G (TGlue c T1 f B) -> entails [] c ->
  has_ty [] G u (TGlue c T1 f B) -> has_ty [] G v B -> tm_eq [] G (unglue c f u) v B ->
  rglued s1 G T1 u p ->
  rglued (SPath s2) G (TPath (ty_dshift B) (app (equiv_fun f) u) v) (plam (tm_dshift (unglue c f u))) w ->
  rglued (shape_of (hfiber T1 B (equiv_fun f) v)) G (hfiber T1 B (equiv_fun f) v)
    (glue_to_fiber c f u) (RPair p w).
Proof.
  intros Hs1 Hs2 HG Hc Hu Hv Ev Gu Gw.
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG Hc Hu Hv Ev) as (HT & HP & HuT & Hp).
  unfold hfiber, glue_to_fiber; cbn [shape_of].
  apply (rglued_skel (SSigma s1 (SPath s2)));
    [cbn [shape_skel]; unfold ty_dshift; rewrite shape_skel_of_dsubst, shape_of_ren, Hs1, Hs2; reflexivity |].
  apply rglued_pair_at;
    [exact Hs1 | | exact HT | exact HP | exact HuT | rewrite hfiber_path_ty; exact Hp | exact Gu |].
  - cbn [shape_skel shape_of]; unfold ty_dshift; rewrite shape_skel_of_dsubst, shape_of_ren, Hs2; reflexivity.
  - rewrite hfiber_path_ty; exact Gw.
Qed.

(** At each stage where [P] holds, and with it the cofibration,
    [glue_to_fiber] of an element glued at a glued Glue line is glued
    to its value. *)
Lemma rglued_glue_to_fiber_eval (P : stage -> Prop) c0 s1 s2 Delta c T1 f B a A1 g B' rho delta
  u U v m sigma :
  (forall tau tau', P tau -> P (dcomp tau' tau)) ->
  (forall tau, P tau -> entails [] (csubst tau c)) ->
  shape_skel s1 = shape_skel (shape_of T1) -> shape_skel s2 = shape_skel (shape_of B) ->
  erel rho rho ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  (forall m tau, P tau -> rglued (SGlue c0 s1 s2) (dctx tau Delta) (ty_dsubst tau (TGlue c T1 f B))
     (tm_dsubst tau u) (eval m U rho delta tau)) ->
  has_ty [] (dctx sigma Delta) (tm_dsubst sigma v) (ty_dsubst sigma B) ->
  tm_eq [] (dctx sigma Delta) (tm_dsubst sigma (unglue c f u)) (tm_dsubst sigma v) (ty_dsubst sigma B) ->
  P sigma ->
  rglued (shape_of (hfiber T1 B (equiv_fun f) v)) (dctx sigma Delta)
    (ty_dsubst sigma (hfiber T1 B (equiv_fun f) v)) (tm_dsubst sigma (glue_to_fiber c f u))
    (eval m (glue_to_fiber a g U) rho delta sigma).
Proof.
Proof.
  intros HP HPc Hs1 Hs2 Rr GL Hu Hv Ev Hps.
  pose proof (glued_ty_dsubst sigma _ _ _ _ _ _ GL) as Gs; cbn [ty_dsubst] in Gs.
  pose proof (glued_ty_line_wf _ _ _ _ _ _ Gs) as HG.
  pose proof (rglued_typed _ _ _ _ _ (Hu 0 sigma Hps)) as Hus; cbn [ty_dsubst] in Hus.
  assert (Hc : entails [] (csubst sigma c)) by exact (HPc _ Hps).
  cbn [tm_dsubst] in Ev.
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG Hc Hus Hv Ev) as (HT & HPt & HuT & Hp).
  assert (Hs2s : shape_skel s2 = shape_skel (shape_of (ty_dsubst sigma B)))
    by (rewrite shape_skel_of_dsubst; exact Hs2).
  rewrite ty_dsubst_hfiber, tm_dsubst_glue_to_fiber.
  apply (rglued_skel (shape_of (hfiber (ty_dsubst sigma T1) (ty_dsubst sigma B)
    (tm_dsubst sigma (equiv_fun f)) (tm_dsubst sigma v))));
    [rewrite <- ty_dsubst_hfiber, shape_skel_of_dsubst; reflexivity |].
  change (tm_dsubst sigma (equiv_fun f)) with (equiv_fun (tm_dsubst sigma f)).
  destruct m as [| m].
  { apply rglued_bot; [reflexivity |].
    unfold hfiber, glue_to_fiber; apply T_pair;
      [exact HT | exact HPt | exact HuT | rewrite hfiber_path_ty; exact Hp]. }
  unfold glue_to_fiber at 2; cbn [eval].
  apply (rglued_glue_to_fiber_at s1 s2);
    [rewrite shape_skel_of_dsubst; exact Hs1 | exact Hs2s | exact HG | exact Hc | exact Hus |
     exact Hv | exact Ev | |].
  - (* where the cofibration holds, the element is glued at [T] *)
    pose proof (Hu m sigma Hps) as H; cbn [rglued ty_dsubst] in H.
    rewrite (Decision.decide_complete _ _ Hc) in H; exact (proj2 H).
  - destruct m as [| m];
      [apply rglued_bot; [cbn; unfold ty_dshift; rewrite shape_skel_of_dsubst, Hs2s; reflexivity |
                          exact Hp] |].
    cbn [eval]; apply rglued_plam_at;
      [unfold ty_dshift; rewrite shape_skel_of_dsubst; exact Hs2s | exact Hp |].
    intros r; rewrite ty_dsubst1_shift, tm_dsubst1_shift.
    (* the path is constant: its [unglue] read at the stage *)
    apply (proj2 (rglued_sim _ _ _ _ _ _ (eval_dsubst_sim m (unglue a g U) dshift (venv sigma rho)
      (dscons r (dcomp sigma delta)) dvar))).
    eapply rglued_req;
      [apply rrel_req, rrel_sym, (eval_restage0 m _ rho delta sigma);
         [exact Rr | apply erel_venv; [exact Rr | apply seq_refl] | intros i; reflexivity] |].
    destruct m as [| m].
    + apply rglued_bot; [exact (eq_sym Hs2s) |].
      destruct (wf_glue_inv _ _ _ _ _ _ HG) as (_ & _ & Hf); exact (T_unglue _ _ _ _ _ _ _ Hf Hus).
    + exact (rglued_unglue_at P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m sigma HP Hs1 Hs2 GL (Hu m)
        (eval_reg m U _ _ Rr) Hps).
Qed.

(** * Contractions of fibers *)

(** The second component of an equivalence glued to its value, applied
    to a point glued to its value, is glued to the value of the
    application in the contractions of the fiber over the point. *)
Lemma glued_equiv_contr_eval sB Delta T B f v F V rho delta :
  erel rho rho -> shape_skel sB = shape_skel (shape_of B) ->
  (forall m, glued (shape_of (equiv T B)) Delta (equiv T B) f (eval m F rho delta)) ->
  (forall m, glued sB Delta B v (eval m V rho delta)) ->
  forall m, glued (shape_of (contractible (hfiber T B (equiv_fun f) v))) Delta
    (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v) (eval m (app (snd F) V) rho delta).
Proof.
Proof.
  intros Rr HsB Gf Gv m.
  pose proof (glued_typed _ _ _ _ _ (Gf 0)) as Hf.
  pose proof (T_snd _ _ _ _ _ Hf) as Hs.
  pose proof (T_fst _ _ _ _ _ Hf) as Hfst.
  unfold equiv in Gf, Hs, Hfst; cbn [shape_of] in Gf.
  (* the second component, a function into the contractions of the fibers *)
  pose proof (glued_snd_eval _ _ _ _ _ _ _ _ _ (fst f) Rr eq_refl Hf Hs (E_refl _ _ _ _ Hfst) Gf)
    as Gs.
  unfold ty_subst1 at 1 in Gs; cbn [ty_subst] in Gs.
  rewrite ty_subst_ren, ty_subst_id, ty_subst_contractible, ty_subst_hfiber in Gs.
  set (C := contractible (hfiber (ty_subst (up (scons (fst f) var)) (ty_ren S (ty_ren S T)))
    (ty_subst (up (scons (fst f) var)) (ty_ren S (ty_ren S B)))
    (tm_subst (up (scons (fst f) var)) (var 1)) (tm_subst (up (scons (fst f) var)) (var 0)))) in *.
  assert (E : ty_subst1 v C = contractible (hfiber T B (equiv_fun f) v)).
  { subst C; unfold ty_subst1; rewrite ty_subst_contractible, ty_subst_hfiber; cbn [tm_subst].
    rewrite !ty_subst_comp, !ty_subst_ren; cbn.
    rewrite tm_subst_ren, tm_subst_id; rewrite !ty_subst_id; reflexivity. }
  intros tau; rewrite <- E, ty_dsubst_subst1.
  set (X := shape_of (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B))
    (var 1) (var 0)))) in *.
  assert (Hk : shape_skel (SPi (shape_of (ty_ren S B)) X) = shape_skel (SPi sB X))
    by (cbn [shape_skel]; rewrite HsB, shape_of_ren; reflexivity).
  (* applied at the stage to the point *)
  assert (R : forall k, rglued X (dctx tau Delta) (ty_subst1 (tm_dsubst tau v) (ty_dsubst tau C))
    (tm_dsubst tau (app (snd f) v))
    (vapp k (eval k (snd F) rho delta tau) (vshift tau (eval k V rho delta)))).
  { intros k; pose proof (Gs k tau) as G; cbn [ty_dsubst shape_of] in G.
    apply (proj1 (rglued_skel _ _ _ _ _ _ Hk)) in G.
    exact (rglued_app _ _ _ _ _ _ _ _ _ k G (vrel_shift _ _ _ _ (eval_reg _ V _ _ Rr) (seq_refl _))
      (glued_dsubst tau _ _ _ _ _ (Gv k))). }
  assert (Hk' : shape_skel X = shape_skel (shape_of (ty_subst1 v C))).
  { subst C; rewrite shape_of_subst1, <- ty_subst_hfiber, <- ty_subst_contractible, shape_of_subst.
    reflexivity. }
  destruct m as [| m].
  - apply rglued_bot; [rewrite !shape_of_subst1, shape_skel_of_dsubst; reflexivity |].
    exact (rglued_typed _ _ _ _ _ (R 0)).
  - exact (proj1 (rglued_skel _ _ _ _ _ _ Hk') (R m)).
Qed.
