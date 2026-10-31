(** The coercion of C3's gluing relation at one environment: from the
    Kan property at one environment at a line (GluingComAtLine.v's
    [glued_com_at]), a coercion of a glued term is glued to its value,
    and from the property at the filler's line its filler is, both
    compositions with the empty tube [abort] under [cbot]; with the
    domain of a glued Π line at a stage of its context, renamed into
    another context and at its closure renamed past a variable, and the
    argument glued at it at the composition's end, the parts of the
    coercion under the [λ] of [com_pi]. Part (d6d4b3c3a) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C3's GluingComPi.v, whose
    [glued_com_rule_pi] coerces the argument of the [λ] and glues the
    coercion's filler in the glued judgments, here at the level of
    values, with FillTyping.v's [kan_ok_coe] for the coercion's
    premises and GluingSubstOrder.v's [glued_ty_sub] for the renamed
    closure.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtSigma,
    CartesianCircle.GluingSubstOrder, CartesianCircle.SubstOrderLaws,
    CartesianCircle.GluingTypes, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComAtSigma.
From Loquat.CartesianCircle Require Import GluingSubstOrder SubstOrderLaws GluingTypes.
From Loquat.CartesianInterval Require Import Decision.
Import ListNotations.

(** * A line whose closure is renamed past a variable *)

(** A line glued at a closure is glued at the closure renamed past a
    variable, under the environment extended by the variable's value. *)
Lemma glued_ty_code_shift s Delta T A rho delta x :
  erel rho rho -> vrel x x -> glued_ty s Delta T A rho delta ->
  glued_ty s Delta T (ty_ren S A) (econs x rho) delta.
Proof.
  intros Rr Hx H.
  replace (ty_ren S A) with (ty_subst (fun n => var (S n)) (ty_dsubst dvar A))
    by (rewrite ty_dsubst_id, <- (ty_subst_id (ty_ren S A)), ty_subst_ren; reflexivity).
  apply glued_ty_sub with (delta' := delta); [exact (erel_econs _ _ _ _ Hx Rr) | apply dcomp_id_r |].
  exists 0; intros m _; exists rho; split; [| exact H].
  intros k j sigma _; destruct (eval_var_cases j (S k) (econs x rho) delta sigma) as [-> | ->];
    [apply rsub_bot | apply rsub_refl].
Qed.

(** * The coercion *)

(** The empty cofibration does not hold. *)
Lemma entails_nil_cbot : ~ entails [] cbot.
Proof. intros H; pose proof (decide_complete [] cbot H) as E; discriminate E. Qed.

(** A glued line is well formed. *)
Lemma glued_ty_line_wf s Delta T A rho delta : glued_ty s Delta T A rho delta -> wf_ty [] Delta T.
Proof.
  intros G; pose proof (rglued_ty_wf _ _ _ _ _ _ (proj2 G dvar)) as H.
  rewrite dctx_id, ty_dsubst_id in H; exact H.
Qed.

(** The empty tube of a coercion. *)
Lemma tube_cbot s Delta A' rho delta T :
  forall m tau, entails [] (csubst tau (cshift (csubst delta cbot))) ->
  rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A') (tm_dsubst tau abort)
    (eval m T (venv dshift rho) (dup delta) tau).
Proof. intros m tau H; exfalso; exact (entails_nil_cbot H). Qed.

(** The coercion of a glued term along a line where the Kan property
    holds. *)
Lemma glued_coe_at s Delta A' A rho delta r r' u U :
  glued_com_at A -> shape_skel s = shape_skel (shape_of A) -> shape_skel s = shape_skel (shape_of A') ->
  erel rho rho -> glued_ty s (dshift_ctx Delta) A' A (venv dshift rho) (dup delta) ->
  has_ty [] Delta u (ty_dsubst1 (dsubst delta r) A') ->
  (forall m, glued s Delta (ty_dsubst1 (dsubst delta r) A') u (eval m U rho delta)) ->
  forall n, glued s Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u)
    (eval n (coe A r r' U) rho delta).
Proof.
  intros IH Hs Hs' Rr GL Hu Hb n.
  exact (IH s Delta A' rho delta r r' cbot abort u abort U n Hs Hs' Rr GL
    (kan_ok_coe [] Delta A' _ _ u (glued_ty_line_wf _ _ _ _ _ _ GL) Hu) (tube_cbot _ _ _ _ _ _) Hb).
Qed.

(** The filler of the coercion, at a line where the Kan property holds
    at the filler's line. *)
Lemma glued_coe_fill_at s Delta A' A rho delta r u U :
  glued_com_at (ty_dsubst (dup dshift) A) -> shape_skel s = shape_skel (shape_of A) ->
  shape_skel s = shape_skel (shape_of A') ->
  erel rho rho -> glued_ty s (dshift_ctx Delta) A' A (venv dshift rho) (dup delta) ->
  has_ty [] Delta u (ty_dsubst1 (dsubst delta r) A') ->
  (forall m, glued s Delta (ty_dsubst1 (dsubst delta r) A') u (eval m U rho delta)) ->
  forall m, glued s (dshift_ctx Delta) A' (fill A' (dsubst delta r) cbot abort u)
    (eval m (fill A r cbot abort U) (venv dshift rho) (dup delta)).
Proof.
  intros IH Hs Hs' Rr GL Hu Hb.
  exact (glued_fill_at s Delta A' A rho delta r (dsubst delta r) cbot abort u abort U IH Hs Hs' Rr GL
    (kan_ok_coe [] Delta A' _ _ u (glued_ty_line_wf _ _ _ _ _ _ GL) Hu) (tube_cbot _ _ _ _ _ _) Hb).
Qed.

(** * The domain of a Π line under a stage and a renaming *)

(** The domain of a glued Π line, at a stage of its context, renamed
    into a context [Delta'], and at its closure renamed past a variable
    whose value is [x]: the line of the coercion under the [λ] of
    [com_pi]. *)
Lemma glued_pi_dom_at s1 s2 Delta A1' B1' A1 B1 rho delta sigma xi Delta' x :
  erel rho rho -> vrel x x ->
  glued_ty (SPi s1 s2) (dshift_ctx Delta) (TPi A1' B1') (TPi A1 B1) (venv dshift rho) (dup delta) ->
  ren_ok xi (dctx sigma Delta) Delta' -> wf_ctx [] Delta' ->
  glued_ty s1 (dshift_ctx Delta') (ty_ren xi (ty_dsubst (dup sigma) A1')) (ty_ren S A1)
    (venv dshift (econs x (renv xi (venv sigma rho)))) (dup (dcomp sigma delta)).
Proof.
  intros Rr Hx GL Hxi HD.
  pose proof (glued_ty_dsubst (dup sigma) _ _ _ _ _ _ GL) as G0.
  replace (dctx (dup sigma) (dshift_ctx Delta)) with (dshift_ctx (dctx sigma Delta)) in G0
    by (rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx sigma Delta)), !dctx_comp;
        apply dctx_ext; intros i; deq).
  change (ty_dsubst (dup sigma) (TPi A1' B1')) with (TPi (ty_dsubst (dup sigma) A1') (ty_dsubst (dup sigma) B1')) in G0.
  pose proof (glued_ty_dom true _ _ _ _ _ _ _ _ _ _ _ G0 (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)) as G1.
  assert (RX : erel (econs x (renv xi (venv sigma rho))) (econs x (renv xi (venv sigma rho))))
    by (apply erel_econs; [exact Hx | apply erel_renv, erel_venv; [exact Rr | apply seq_refl]]).
  pose proof (glued_ty_code_shift _ _ _ _ _ _ (vshift dshift x)
    (proj1 G1) (vrel_shift _ _ _ _ Hx (seq_refl _)) G1) as G2.
  refine (glued_ty_ext _ _ _ _ _ _ _ _ G2 (erel_venv _ _ _ _ RX (seq_refl _)) _ _).
  - apply env_req_of_erel; intros [| k] s s' Hs.
    + apply Hx; intros i; unfold dcomp; apply dsubst_seq, Hs.
    + apply rrel_ren, Rr; intros i; unfold dcomp; cbn; unfold dshift_dim; rewrite dsubst_comp;
      apply dsubst_ext; intros j; cbn; apply Hs.
  - intros [| i]; unfold dcomp; deq.
Qed.

(** The argument of the [λ] of [com_pi], glued at the domain's line at
    the composition's end. *)
Lemma glued_pi_arg_at s1 A1' rho delta sigma xi Delta' x b r :
  shape_skel s1 = shape_skel (shape_of A1') ->
  (forall tau, rglued s1 (dctx tau Delta') (ty_dsubst tau (ty_ren xi (ty_dsubst sigma (ty_dsubst1 (dsubst delta r) A1'))))
     (tm_dsubst tau b) (x tau)) ->
  forall m, glued s1 Delta' (ty_dsubst1 (dsubst (dcomp sigma delta) r) (ty_ren xi (ty_dsubst (dup sigma) A1')))
    b (eval m (var 0) (econs x (renv xi (venv sigma rho))) (dcomp sigma delta)).
Proof.
  intros Hs Gx m tau.
  replace (ty_dsubst1 (dsubst (dcomp sigma delta) r) (ty_ren xi (ty_dsubst (dup sigma) A1')))
    with (ty_ren xi (ty_dsubst sigma (ty_dsubst1 (dsubst delta r) A1'))).
  2: { rewrite <- ty_ren_dsubst1; f_equal; unfold ty_dsubst1; rewrite !ty_dsubst_comp;
       apply ty_dsubst_ext; intros [| i]; unfold dcomp; deq. }
  destruct m as [| m]; [| exact (Gx tau)].
  apply rglued_bot; [rewrite shape_skel_of_dsubst, shape_of_ren; unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; symmetry; exact Hs |].
  exact (rglued_typed _ _ _ _ _ (Gx tau)).
Qed.

(** * Examples *)

(** The coercion of a glued boolean along the line [bool]. *)
Example glued_coe_at_bool Delta rho delta r r' u U :
  erel rho rho -> glued_ty SBool (dshift_ctx Delta) TBool TBool (venv dshift rho) (dup delta) ->
  has_ty [] Delta u TBool -> (forall m, glued SBool Delta TBool u (eval m U rho delta)) ->
  forall n, glued SBool Delta TBool (coe TBool (dsubst delta r) (dsubst delta r') u)
    (eval n (coe TBool r r' U) rho delta).
Proof. exact (glued_coe_at SBool Delta TBool TBool rho delta r r' u U glued_com_at_bool eq_refl eq_refl). Qed.
