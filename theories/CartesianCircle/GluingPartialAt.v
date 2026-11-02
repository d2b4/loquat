(** Partial elements at the stages where their cofibrations hold,
    toward the weak glue at one environment (GluingWglueAt.v): a term
    glued to its value at the stages of a property closed under further
    stages is glued there shifted past a fresh dimension
    ([rglued_dshift_at]); so is a pair's second component at a Σ type
    ([rglued_snd_at]), the [unglue] of an element of a Glue type, glued
    to the value of [unglue] ([rglued_unglue_eval_at]), and a path
    applied to the fresh dimension, the tube of a composition
    ([rglued_path_tube_at]). Part (l4c2b4a) of
    docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingFiber.v, whose
    [glued_wglue] glues these parts in the glued judgments, here at the
    level of values, as GluingReflectionLaws.v's [rglued_unglue_at]
    does for [unglue].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingContrAt,
    CartesianCircle.GluingComAtPath, CartesianCircle.GluingComAtCoe,
    CartesianCircle.GluingReflectionLaws,
    CartesianCircle.GluingTypeParts, CartesianCircle.EvalStageExt,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingContrAt.
From Loquat.CartesianCircle Require Import GluingComAtPath GluingComAtCoe GluingReflectionLaws
  GluingTypeParts EvalStageExt.
Import ListNotations.

(** A term glued to its value at the stages of a property closed under
    further stages is glued, shifted past a fresh dimension, to the
    shifted value's reading. *)
Lemma rglued_dshift_at (P : stage -> Prop) s Delta T u t rho delta m tau :
  erel rho rho ->
  (forall m tau, P tau -> rglued s (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau u) (eval m t rho delta tau)) ->
  P (dcomp tau dshift) ->
  rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (ty_dshift T)) (tm_dsubst tau (tm_dshift u))
    (eval m (tm_dshift t) (venv dshift rho) (dup delta) tau).
Proof.
  intros Rr H HP.
  assert (Rr1 : erel (venv dshift rho) (venv dshift rho))
    by (apply erel_venv; [exact Rr | apply seq_refl]).
  apply (proj2 (rglued_sim _ _ _ _ _ _ (eval_dsubst_sim m t dshift (venv dshift rho) (dup delta) tau))).
  refine (rglued_eqs _ _ _ _ _ _ _ _ _ (H m _ HP) _ _ _ _).
  - rewrite <- dctx_dshift, dctx_comp; reflexivity.
  - unfold ty_dshift; rewrite ty_dsubst_comp; reflexivity.
  - unfold tm_dshift; rewrite tm_dsubst_comp; reflexivity.
  - apply rrel_req, rrel_sym, (eval_restage m t rho delta dshift); [exact Rr | exact Rr1 |].
    intros i; unfold dcomp; deq.
Qed.

(** The second component of a pair so glued at a Σ type. *)
Lemma rglued_snd_at (P : stage -> Prop) s1 s2 Delta A1 B1 u t rho delta :
  (forall tau tau', P tau -> P (dcomp tau' tau)) -> erel rho rho ->
  shape_skel s2 = shape_skel (shape_of B1) ->
  (forall m tau, P tau -> rglued (SSigma s1 s2) (dctx tau Delta) (ty_dsubst tau (TSigma A1 B1))
     (tm_dsubst tau u) (eval m t rho delta tau)) ->
  forall m sigma, P sigma -> rglued s2 (dctx sigma Delta) (ty_dsubst sigma (ty_subst1 (fst u) B1))
    (tm_dsubst sigma (snd u)) (eval m (snd t) rho delta sigma).
Proof.
  intros HP Rr Hs H m sigma Hps.
  pose proof (rglued_typed _ _ _ _ _ (H 0 sigma Hps)) as Hu'; cbn [ty_dsubst] in Hu'.
  pose proof (T_snd _ _ _ _ _ Hu') as Hsu'.
  rewrite ty_dsubst_subst1; cbn [tm_dsubst].
  assert (Hk : shape_skel s2 = shape_skel (shape_of (ty_subst1 (fst (tm_dsubst sigma u))
    (ty_dsubst sigma B1)))) by (rewrite shape_of_subst1, shape_skel_of_dsubst; exact Hs).
  destruct m as [| m]; [exact (rglued_bot _ _ _ _ (eq_sym Hk) Hsu') |].
  pose proof (has_ty_wf_ty _ _ _ _ Hu') as HS; apply wf_sigma_inv in HS as [HA HB].
  set (G := dctx sigma Delta) in *.
  pose proof (proj1 (eval_vrel m) t rho rho delta delta Rr (seq_refl _)) as Ha.
  set (x := vshift sigma (fun s => vfst (eval m t rho delta s))).
  assert (Hx : vrel x x)
    by (intros s s' Hs'; apply rrel_fst, Ha; intros i; unfold dcomp; apply dsubst_seq, Hs').
  assert (Hxg : forall tau, rglued s1 (dctx tau G) (ty_dsubst tau (ty_ren (fun k => k) (ty_dsubst sigma A1)))
     (tm_dsubst tau (fst (tm_ren (fun k => k) (tm_dsubst sigma u)))) (x tau)).
  { intros tau; rewrite ty_ren_id, tm_ren_id.
    refine (rglued_eqs _ _ _ _ _ _ _ _ _ (proj1 (proj2 (H m (dcomp tau sigma) (HP _ _ Hps)))) _ _ _
      (req_refl _)).
    - unfold G; rewrite dctx_comp; reflexivity.
    - rewrite ty_dsubst_comp; reflexivity.
    - cbn [tm_dsubst]; rewrite tm_dsubst_comp; reflexivity. }
  pose proof (proj2 (proj2 (H m sigma Hps)) _ _ (ren_ok_id _) (wf_ty_wf_ctx _ _ _ HA) x Hx Hxg) as G2.
  rewrite ty_ren_up_id, tm_ren_id in G2.
  exact (rglued_req _ _ _ _ _ _ (req_snd _ _ _ _ (req_sym _ _ (rd_ren_id _)) (fun s => req_refl _)) G2).
Qed.

(** The [unglue] of an element so glued at a Glue type, glued to the
    value of [unglue] ([rglued_unglue_at]). *)
Lemma rglued_unglue_eval_at (P : stage -> Prop) c0 s1 s2 Delta c T1 f B a A1 g B' rho delta u U :
  (forall tau tau', P tau -> P (dcomp tau' tau)) -> erel rho rho ->
  shape_skel s1 = shape_skel (shape_of T1) -> shape_skel s2 = shape_skel (shape_of B) ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  (forall m tau, P tau -> rglued (SGlue c0 s1 s2) (dctx tau Delta) (ty_dsubst tau (TGlue c T1 f B))
     (tm_dsubst tau u) (eval m U rho delta tau)) ->
  forall m sigma, P sigma -> rglued s2 (dctx sigma Delta) (ty_dsubst sigma B)
    (tm_dsubst sigma (unglue c f u)) (eval m (unglue a g U) rho delta sigma).
Proof.
  intros HP Rr Hs1 Hs2 GL Hu [| m] sigma Hps.
  - pose proof (glued_ty_line_wf _ _ _ _ _ _ (glued_ty_dsubst sigma _ _ _ _ _ _ GL)) as HG.
    pose proof (rglued_typed _ _ _ _ _ (Hu 0 sigma Hps)) as Hus.
    cbn [ty_dsubst] in HG, Hus.
    apply rglued_bot; [rewrite shape_skel_of_dsubst; symmetry; exact Hs2 |].
    destruct (wf_glue_inv _ _ _ _ _ _ HG) as (_ & _ & Hf); exact (T_unglue _ _ _ _ _ _ _ Hf Hus).
  - exact (rglued_unglue_at P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m sigma HP Hs1 Hs2 GL (Hu m)
      (eval_reg m U _ _ Rr) Hps).
Qed.

(** A path so glued, applied to the fresh dimension: the tube of the
    composition adjusting the weak glue's base. *)
Lemma rglued_path_tube_at (P : stage -> Prop) s Delta B0 p0 p1 u t rho delta m tau :
  erel rho rho -> shape_skel s = shape_skel (shape_of B0) ->
  (forall m tau, P tau -> rglued (SPath s) (dctx tau Delta) (ty_dsubst tau (TPath (ty_dshift B0) p0 p1))
     (tm_dsubst tau u) (eval m t rho delta tau)) ->
  P (dcomp tau dshift) ->
  rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (ty_dshift B0))
    (tm_dsubst tau (papp (tm_dshift u) (dvar 0))) (eval m (papp (tm_dshift t) (dvar 0)) (venv dshift rho) (dup delta) tau).
Proof.
  intros Rr Hs H HP.
  assert (R : forall k, rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (ty_dshift B0))
    (papp (tm_dsubst tau (tm_dshift u)) (dsubst tau (dvar 0)))
    (vpapp k (eval k (tm_dshift t) (venv dshift rho) (dup delta) tau) (dsubst tau (dvar 0)))).
  { intros k.
    pose proof (rglued_dshift_at P _ _ _ _ _ _ _ k tau Rr H HP) as G; unfold ty_dshift in G at 1;
      cbn [ty_dsubst] in G.
    pose proof (rglued_path_elim _ _ _ _ _ _ _ G (dsubst tau (dvar 0)) k) as G'.
    assert (E : ty_dsubst1 (dsubst tau (dvar 0)) (ty_dsubst (dup tau) (ty_dsubst (dup dshift) (ty_dshift B0)))
      = ty_dsubst tau (ty_dshift B0))
      by (unfold ty_dsubst1, ty_dshift; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros i;
          unfold dcomp; deq).
    rewrite <- E; exact G'. }
  destruct m as [| m]; [| exact (R m)].
  apply rglued_bot; [unfold ty_dshift; rewrite !shape_skel_of_dsubst; symmetry; exact Hs |].
  exact (rglued_typed _ _ _ _ _ (R 0)).
Qed.
