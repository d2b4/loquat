(** The parts of the composition in a universe ([com_u], ComU.v) as GluingGlueAt.v's record [gglue_given]
    ([gglue_given_com_u]): given a composition's premises at [TU j], each field at a stage where the
    cofibration holds reads GluingComUParts.v at that stage, at the premises moved there by
    GluingKanStage.v's [gcom_prem_later]. Part (n4e6d3c2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeKanUEquiv.v's [cuhyps_equiv_bundle], the same move to every later
    stage in the completeness model. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Import GluingComUParts GluingKanStage GluingGlueAt GluingUniv NbeKanUGlueOff NbeKanIcomX.
Import ListNotations.

(** * The parts as a record *)

Section Given.
Variables (l j : nat) (rho : cenv) (delta : stage) (Delta : list ty) (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TU j) rho delta Delta (TU j) r r' a t b T B)
  (GK : forall X rho delta, cereg rho -> gkan j X rho delta).

Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').
Local Notation a1 := (csubst delta a).
Local Notation Pi := (tsplit a1 (tm_dsubst1 r2 t) (ceq r1 r2) b).
Local Notation Fi := (tsplit a1 (pair (coe_fun t r2 r1) (coe_is_equiv t r1 r2)) (ceq r1 r2) (id_equiv (TEl b))).
Local Notation Pc := (tsplit a (tm_dsubst1 r' T) (ceq r r') B).
Local Notation Fc := (tsplit a (pair (coe_fun T r' r) (coe_is_equiv T r r')) (ceq r r') (id_equiv (TEl B))).

Let GS z : cereg (cenv_shift z rho) := cereg_shift z _ G.

(** The premises at a later stage. *)
Let Pm z : gcom_prem l (TU j) (cenv_shift z rho) (dcomp z delta) (dctx z Delta) (TU j) r r' a (tm_dsubst (dup z) t) (tm_dsubst z b) T B :=
  gcom_prem_later _ _ _ _ z _ _ _ _ _ _ _ _ _ G H
    (ckan_at_univ _ _ _ _ _ (GS z) (GS z) (cuniv_all_el _ _ _ _ (GS z) (GS z)) (cuhyps_kan_all _ _ _ _ (GS z) (GS z))).

Lemma tm_dsubst_com_u_part z : tm_dsubst z Pi =
  (tsplit (csubst (dcomp z delta) a) (tm_dsubst1 (dsubst (dcomp z delta) r') (tm_dsubst (dup z) t))
    (ceq (dsubst (dcomp z delta) r) (dsubst (dcomp z delta) r')) (tm_dsubst z b)).
Proof.
  cbn [tm_dsubst csubst dsubst]; rewrite tm_dsubst_dsubst1, csubst_comp, !dsubst_dcomp; reflexivity.
Qed.

Lemma tm_dsubst_com_u_fun z : tm_dsubst z Fi =
  (tsplit (csubst (dcomp z delta) a)
    (pair (coe_fun (tm_dsubst (dup z) t) (dsubst (dcomp z delta) r') (dsubst (dcomp z delta) r))
      (coe_is_equiv (tm_dsubst (dup z) t) (dsubst (dcomp z delta) r) (dsubst (dcomp z delta) r')))
    (ceq (dsubst (dcomp z delta) r) (dsubst (dcomp z delta) r')) (id_equiv (TEl (tm_dsubst z b)))).
Proof.
  cbn [tm_dsubst csubst]; rewrite tm_dsubst_coe_fun, tm_dsubst_coe_is_equiv, tm_dsubst_id_equiv, csubst_comp, !dsubst_dcomp; reflexivity.
Qed.

Lemma ty_dsubst_com_u_equiv z : ty_dsubst z (equiv (TEl Pi) (TEl b)) = equiv (TEl
  (tsplit (csubst (dcomp z delta) a) (tm_dsubst1 (dsubst (dcomp z delta) r') (tm_dsubst (dup z) t))
    (ceq (dsubst (dcomp z delta) r) (dsubst (dcomp z delta) r')) (tm_dsubst z b))) (TEl (tm_dsubst z b)).
Proof. rewrite ty_dsubst_equiv; cbn [ty_dsubst]; rewrite tm_dsubst_com_u_part; reflexivity. Qed.

(** A type glued at each stage where the cofibration holds is glued at every stage after one. *)
Let gty_of_one X A : (forall z, Semantics.sat (dcomp z delta) (cor a (ceq r r')) ->
    gty_one j A (cenv_shift z rho) (dcomp z delta) (dctx z Delta) (ty_dsubst z X)) ->
  forall s, Semantics.sat (dcomp s delta) (cor a (ceq r r')) ->
    gty j A (cenv_shift s rho) (dcomp s delta) (dctx s Delta) (ty_dsubst s X).
Proof.
  intros Hz s Hs sigma.
  assert (Sz : Semantics.sat (dcomp (dcomp sigma s) delta) (cor a (ceq r r')))
    by exact (proj1 (sat_later_iff sigma s delta _) (sat_later sigma _ _ Hs)).
  pose proof (gty_one_ext _ _ _ _ _ _ _ _ (GS _) (cereg_shift sigma _ (GS s)) (ceenv_later sigma s rho G)
    (fun i => dcomp_assoc sigma s delta i) (Hz _ Sz)) as Y.
  rewrite ty_dsubst_comp, dctx_comp; exact Y.
Qed.

Theorem gglue_given_com_u :
  gglue_given j (cor a (ceq r r')) (TEl Pc) Fc (TEl B) rho delta Delta (TEl Pi) Fi (TEl b).
Proof.
  assert (Sa : forall s, decide [] (csubst (dcomp s delta) (cor a (ceq r r'))) = true -> Semantics.sat (dcomp s delta) (cor a (ceq r r')))
    by (intros s Hd; exact (proj1 (decide_csubst _ _) Hd)).
  constructor; intros s Hd; pose proof (Sa s Hd) as Hs.
  - refine (gty_of_one _ _ _ s Hs); intros z Hz; cbn [ty_dsubst]; rewrite tm_dsubst_com_u_part.
    exact (gty_one_com_u_part _ _ _ _ _ _ _ _ _ _ _ _ (GS z) (Pm z) Hz).
  - refine (gty_of_one _ _ _ s Hs); intros z Hz; rewrite ty_dsubst_com_u_equiv.
    exact (gty_one_com_u_equiv _ _ _ _ _ _ _ _ _ _ _ _ (GS z) (Pm z) Hz).
  - rewrite ty_dsubst_com_u_equiv, tm_dsubst_com_u_fun.
    exact (proj1 (gl_com_u_equiv _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (Pm s) GK Hs)).
  - rewrite ty_dsubst_com_u_equiv, tm_dsubst_com_u_fun.
    exact (proj2 (gl_com_u_equiv _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (Pm s) GK Hs)).
  - exact (cper_com_u_equiv _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (Pm s) Hs).
  - rewrite ty_dsubst_com_u_equiv.
    exact (gty_rel_com_u_equiv _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (Pm s) Hs).
Qed.

(** The base's decoding is glued at the closure. *)
Theorem gty_com_u_base : gty j (TEl B) rho delta Delta (TEl b).
Proof. intros s; exact (gty_one_com_u_base _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (Pm s)). Qed.

(** The part reads back where the cofibration holds. *)
Theorem gcode_nf_com_u_given s : decide [] (csubst (dcomp s delta) (cor a (ceq r r'))) = true ->
  gcode_nf j Pc (cenv_shift s rho) (dcomp s delta) (dctx s Delta) (tm_dsubst s Pi).
Proof.
  intros Hd; rewrite tm_dsubst_com_u_part.
  exact (gcode_nf_com_u_part _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (Pm s) (proj1 (decide_csubst _ _) Hd)).
Qed.

End Given.

(** * Examples *)

(** Along a trivial direction the parts form the record, whatever the tube's cofibration. *)
Example gglue_given_com_u_refl l j rho delta Delta r a t b T B : cereg rho ->
  gcom_prem l (TU j) rho delta Delta (TU j) r r a t b T B ->
  (forall X rho delta, cereg rho -> gkan j X rho delta) ->
  gglue_given j (cor a (ceq r r)) (TEl (tsplit a (tm_dsubst1 r T) (ceq r r) B))
    (tsplit a (pair (coe_fun T r r) (coe_is_equiv T r r)) (ceq r r) (id_equiv (TEl B))) (TEl B) rho delta Delta
    (TEl (tsplit (csubst delta a) (tm_dsubst1 (dsubst delta r) t) (ceq (dsubst delta r) (dsubst delta r)) b))
    (tsplit (csubst delta a) (pair (coe_fun t (dsubst delta r) (dsubst delta r)) (coe_is_equiv t (dsubst delta r) (dsubst delta r)))
      (ceq (dsubst delta r) (dsubst delta r)) (id_equiv (TEl b))) (TEl b).
Proof. intros G H GK; exact (gglue_given_com_u _ _ _ _ _ _ _ _ _ _ _ _ G H GK). Qed.
