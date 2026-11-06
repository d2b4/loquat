(** A composition's parts in C4's gluing family at the stages of its line: a type glued at
    one stage of each later stage, glued at every stage ([gty_of_stages]); the tube and the
    base, from one stage of each to every stage ([gp_tube_gl], [gp_base_gl]); one stage of
    a term glued at every stage ([gl_one_of_gl]); and the closure and stage of a line's
    generic instance at a later stage ([line_env], [line_seq]). Part (n4e4d1) of C4's Norm
    (docs/plans/c4-norm.md), from what Π and Σ lines share.

    Source: Written here, following C3's GluingComAtPi.v (CartesianCircle), where [glued] is
    at every stage already.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanStage.
From Loquat.CartesianUniverses Require Import NbeNeApp.
Import ListNotations.

(** * A type at every stage *)

Lemma gty_of_stages l A rho delta Gamma L : cereg rho ->
  (forall s x, gty_one l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Gamma) (ty_dsubst (dscons x s) L)) ->
  forall s x, gty l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Gamma) (ty_dsubst (dscons x s) L).
Proof.
  intros G H s x tau.
  pose proof (H (dcomp tau s) (dsubst tau x)) as Hp.
  assert (Ty : ty_dsubst tau (ty_dsubst (dscons x s) L) = ty_dsubst (dscons (dsubst tau x) (dcomp tau s)) L).
  { rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; reflexivity. }
  rewrite dctx_comp, Ty.
  refine (gty_one_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ (cereg_shift _ _ G)) (ceenv_sym _ _ (ceenv_shift_comp tau s _ G)) _ Hp).
  intros [| i]; [reflexivity | exact (dcomp_assoc tau s delta i)].
Qed.

(** * The tube and the base at every stage *)

Lemma gp_tube_gl l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B -> forall s x, Semantics.sat (dcomp s delta) a ->
  gl l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A')
    (tm_dsubst (dscons x s) t) (ctube T rho delta s x).
Proof.
  intros G H s x Ha tau.
  assert (Sk : Semantics.sat (dcomp (dcomp tau s) delta) a)
    by exact (proj2 (Semantics.sat_ext _ _ a (dcomp_assoc tau s delta)) (Semantics.sat_mono _ _ _ Ha)).
  destruct (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H (dcomp tau s) (dsubst tau x) Sk) as (P & E & D & Hp).
  assert (Ty : ty_dsubst tau (ty_dsubst (dscons x s) A') = ty_dsubst (dscons (dsubst tau x) (dcomp tau s)) A').
  { rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; reflexivity. }
  assert (Tt : tm_dsubst tau (tm_dsubst (dscons x s) t) = tm_dsubst (dscons (dsubst tau x) (dcomp tau s)) t).
  { rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| i]; reflexivity. }
  rewrite dctx_comp, Ty, Tt.
  pose proof (cereg_shift (dcomp tau s) _ G) as G1.
  pose proof (cereg_shift tau _ (cereg_shift s _ G)) as G2.
  assert (Sq : seq (dscons (dsubst tau x) (dcomp (dcomp tau s) delta)) (dcomp tau (dscons x (dcomp s delta))))
    by (intros [| i]; [reflexivity | exact (dcomp_assoc tau s delta i)]).
  pose proof (glu_ext _ _ _ _ _ _ _ _ G1 G2 (ceenv_sym _ _ (ceenv_shift_comp tau s _ G)) Sq D) as D1.
  exists P, E; split; [exact D1 |].
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 G2 _ _ Hp).
  - apply creg_shift, creg_eval, cereg_shift, G.
  - exact (comp_eq_sym _ _ (comp_eq_ctube_shift T rho delta s x tau G)).
Qed.

Lemma gp_base_gl l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  gl l A (cenv_shift dvar rho) (dscons (dsubst delta r) (dcomp dvar delta)) (dctx dvar Delta)
    (ty_dsubst (dscons (dsubst delta r) dvar) A') b (ceval B rho delta).
Proof.
  intros G H; rewrite dctx_id.
  refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ G (cereg_shift _ _ G) (ceenv_sym _ _ (ceenv_shift_dvar _ G)) _ (creg_eval _ _ _ G)
    (comp_eq_refl _) (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  intros [| i]; [reflexivity | exact (seq_sym _ _ (dcomp_id_l delta) i)].
Qed.

(** * One stage of a term *)

Lemma gl_one_of_gl l Y rho0 delta0 Gamma Z u c : cereg rho0 -> creg c ->
  gl l Y rho0 delta0 Gamma Z u c -> gl_one l Y rho0 delta0 Gamma Z u c.
Proof.
  intros G0 Rc Hg; destruct (Hg dvar) as (P & E & D & Hp).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hp.
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G0) G0 (ceenv_shift_dvar _ G0) (dcomp_id_l _) D) as D1.
  exists P, E; split; [exact D1 |].
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 G0 Rc (comp_eq_shift_dvar _ Rc) Hp).
Qed.

(** * A line's generic instance at a later stage *)

(** Its closure and stage, against the context's. *)
Lemma line_env rho (G : cereg rho) xi s x :
  ceenv (cenv_ren xi (cenv_shift (dscons x s) (cenv_shift dshift rho))) (cenv_shift s (cenv_ren xi (cenv_shift dvar rho))).
Proof.
  refine (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) _)) (ceenv_ren_shift xi s dvar rho G)).
  intros k; apply comp_eq_refl.
Qed.

Lemma line_seq delta s x :
  seq (dcomp (dscons x s) (dscons (dvar 0) (dcomp dshift delta))) (dscons x (dcomp s (dcomp dvar delta))).
Proof.
  intros [| i]; [reflexivity |]; unfold dcomp; cbn [dscons]; unfold dshift_dim.
  rewrite dsubst_comp, dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

(** * Examples *)

(** A boolean line glued at one stage of each later stage is glued at every stage. *)
Example gty_of_stages_bool l rho delta Gamma L : cereg rho ->
  (forall s x, gty_one l TBool (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Gamma) (ty_dsubst (dscons x s) L)) ->
  gty l TBool (cenv_shift dvar rho) (dscons (dvar 0) (dcomp dvar delta)) (dctx dvar Gamma) (ty_dsubst (dscons (dvar 0) dvar) L).
Proof. intros G H; exact (gty_of_stages _ _ _ _ _ _ G H dvar (dvar 0)). Qed.
