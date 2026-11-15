(** The Kan predicate of C5's gluing family (GluingKan.v) where no type
    former is read: along a trivial direction, a composition is its base
    ([gcom_refl]); where the cofibration holds, its tube ([gcom_tube]),
    with the tube at the line's stages ([gcom_line]); so the predicate
    holds given the case off both ([gkan_of_off]). It is split from
    GluingKanBound.v, since these read the composition's relations from
    its tie (GluingKanTieValid.v). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanOff.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export GluingKanBound.
From Loquat.CartesianTarget Require Import KanTyping GluingReflect GluingKanTieValid.
Import ListNotations.

(** * A composition's boundary and its tube at the line's stages *)

Section Bound.
Variables (l : nat) (A : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l A rho delta Delta A' r r' a t b T B).

Local Notation D' := (dscons (dsubst delta r') delta).
Local Notation c := (ceval (com A r r' a T B) rho delta).

Lemma gcom_end : exists P E, glu l A rho D' P E /\ P Delta (ty_dsubst1 (dsubst delta r') A').
Proof. exact (gty_one_end _ _ _ _ _ _ _ G (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar _)). Qed.

Lemma gcom_typed : has_ty [] Delta (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
  (ty_dsubst1 (dsubst delta r') A').
Proof. exact (has_ty_kan _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)). Qed.

(** Along a trivial direction, the base. *)
Lemma gcom_refl : dsubst delta r = dsubst delta r' ->
  gl_one l A rho D' Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) c.
Proof.
  intros Er.
  destruct gcom_end as (P & E & D & Hp).
  pose proof gcom_typed as Hc.
  pose proof (gcom_rel_base _ _ _ _ _ _ _ _ _ _ _ _ _ G H Er) as Pc.
  pose proof (cper_sym _ _ _ _ _ G Pc) as Pb.
  pose proof (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Gb.
  exists P, E; split; [exact D |].
  rewrite <- Er in Hc, D, Hp, Pb |- *.
  pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ G (proj1 (cper_reg _ _ _ _ _ Pb)) D Gb) as He.
  pose proof (proj2 (cper_reg _ _ _ _ _ Pb)) as Rc.
  refine (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ D G (gl_one_along l l _ _ _ _ _ _ _ _ _ _ G Pb D _) _ _).
  - exists P, E; exact (Logic.conj D He).
  - exact (tm_eq_ty_refl _ _ _ _ (Typing.E_refl _ _ _ _ Hc)).
  - exact (E_sym _ _ _ _ _ (E_com_refl _ _ _ _ _ _ _ _ Hc (CartesianInterval_Conj.Entailment.E_refl _ _))).
Qed.

(** Where the cofibration holds, the tube at the target. *)
Lemma gcom_tube : Semantics.sat delta a ->
  gl_one l A rho D' Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) c.
Proof.
  intros Sa.
  destruct gcom_end as (P & E & D & Hp).
  pose proof gcom_typed as Hc.
  assert (Q : seq (dcomp dvar delta) delta) by exact (dcomp_id_l delta).
  assert (Sa0 : Semantics.sat (dcomp dvar delta) a) by exact (proj2 (CartesianInterval_Conj.Semantics.sat_ext _ _ _ Q) Sa).
  destruct (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar (dsubst delta r') Sa0) as (P1 & E1 & D1 & He1).
  rewrite dctx_id in He1.
  assert (Qd : seq (dscons (dsubst delta r') (dcomp dvar delta)) D') by (intros [| i]; [reflexivity | exact (Q i)]).
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) Qd D1) as D2.
  pose proof (creg_eval T _ D' G) as RT.
  pose proof (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D2 G RT
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) Qd) He1) as He2.
  exists P, E; split; [exact D |].
  pose proof (cper_sym _ _ _ _ _ G (gcom_rel_tube _ _ _ _ _ _ _ _ _ _ _ _ _ G H Sa)) as Pt.
  refine (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ D G (gl_one_along l l _ _ _ _ _ _ _ _ _ _ G Pt D _) _ _).
  - exists P1, E1; exact (Logic.conj D2 He2).
  - exact (tm_eq_ty_refl _ _ _ _ (Typing.E_refl _ _ _ _ Hc)).
  - apply E_sym; exact (E_com_tube _ _ _ _ _ _ _ _ Hc (decide_sound _ _ (proj2 (NbeStageCases.decide_csat _ _) Sa))).
Qed.

Local Notation E0 := (cenv_shift dshift (cenv_shift dvar rho)).
Local Notation d := (dcomp dvar delta).

Lemma gcom_line_seq theta :
  seq (dscons (theta 0) (dcomp (fun n => theta (S n)) delta)) (dcomp theta (dup d)).
Proof.
  intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; unfold dshift_dim.
  rewrite !dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

(** The tube, at each stage of the line where the cofibration holds, under the
    environment and stage evaluation reads it at. *)
Lemma gcom_line theta : Semantics.sat theta (cshift (csubst d a)) ->
  let X := comp_shift theta (ceval T E0 (dup d)) in
  gl_one l A (cenv_shift theta E0) (dcomp theta (dup d)) (dctx theta (dshift_ctx Delta))
    (ty_dsubst theta A') (tm_dsubst theta t) X /\
  gtie (dctx theta (dshift_ctx Delta)) (ty_dsubst theta A') (tm_dsubst theta t) X /\
  cper A (cenv_shift theta E0) (dcomp theta (dup d)) X X.
Proof.
  intros Hs X.
  set (s := fun n => theta (S n)) in *.
  assert (GE : cereg E0) by (apply cereg_shift, cereg_shift, G).
  assert (Sa : Semantics.sat (dcomp s delta) a).
  { apply NbeStageCases.sat_cshift in Hs.
    apply CartesianInterval_Conj.Semantics.sat_csubst in Hs.
    refine (proj1 (CartesianInterval_Conj.Semantics.sat_ext _ _ _ _) Hs); intros i; cbn beta; unfold dcomp.
    rewrite dsubst_id; reflexivity. }
  pose proof (gcom_line_seq theta) as Hd.
  assert (Hq : seq (dcomp theta (dcomp dshift dvar)) s).
  { intros i; unfold dcomp; cbn; reflexivity. }
  assert (He' : ceenv (cenv_shift s rho) (cenv_shift theta E0)).
  { apply ceenv_sym; refine (ceenv_trans _ _ _ (ceenv_shift theta _ _ (ceenv_shift_comp _ _ _ G)) _).
    refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) _).
    exact (ceenv_shift_seq _ _ _ G Hq). }
  assert (RX : creg X) by (apply creg_shift, creg_eval, GE).
  assert (Hc : comp_eq (ctube T rho delta s (theta 0)) X).
  { apply comp_eq_sym; refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE) _).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ He') (seq_sym _ _ Hd)). }
  assert (Ctx : dctx theta (dshift_ctx Delta) = dctx s Delta)
    by exact (proj2 (ctx_dsubst_shift1 theta s [] Delta (fun _ => eq_refl))).
  assert (Ty : ty_dsubst theta A' = ty_dsubst (dscons (theta 0) s) A')
    by (apply ty_dsubst_ext; intros [| i]; reflexivity).
  assert (Tm : tm_dsubst theta t = tm_dsubst (dscons (theta 0) s) t)
    by (apply tm_dsubst_ext; intros [| i]; reflexivity).
  rewrite Ctx, Ty, Tm.
  pose proof (cereg_shift s _ G) as Gs.
  pose proof (cereg_shift theta _ GE) as Gt.
  split; [| split].
  - destruct (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H s (theta 0) Sa) as (P & E & D & He).
    pose proof (glu_ext _ _ _ _ _ _ _ _ Gs Gt He' Hd D) as D1.
    exists P, E; split; [exact D1 |].
    exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 Gt RX Hc He).
  - exact (gtie_ext _ _ _ _ _ RX Hc (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s (theta 0) Sa)).
  - pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H)))))) s (theta 0) Sa) as Pt.
    exact (cper_move _ _ _ _ _ _ _ _ _ Gs Gt He' Hd Hc Hc RX RX Pt).
Qed.

(** The tube is glued at every later stage of a stage of the line. *)
Lemma gcom_line_gl k : Semantics.sat k (cshift (csubst d a)) ->
  gl l A (cenv_shift k E0) (dcomp k (dup d)) (dctx k (dshift_ctx Delta)) (ty_dsubst k A')
    (tm_dsubst k t) (comp_shift k (ceval T E0 (dup d))).
Proof.
  intros Hs tau.
  assert (GE : cereg E0) by (apply cereg_shift, cereg_shift, G).
  assert (Sk : Semantics.sat (dcomp tau k) (cshift (csubst d a)))
    by exact (CartesianInterval_Conj.Semantics.sat_mono _ _ _ Hs).
  destruct (proj1 (gcom_line _ Sk)) as (P & E & D & He).
  rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  pose proof (ceenv_sym _ _ (ceenv_shift_comp tau k _ GE)) as Ee.
  pose proof (cereg_shift (dcomp tau k) _ GE) as G1.
  pose proof (cereg_shift tau _ (cereg_shift k _ GE)) as G2.
  pose proof (glu_ext _ _ _ _ _ _ _ _ G1 G2 Ee (dcomp_assoc tau k (dup d)) D) as D1.
  exists P, E; split; [exact D1 |].
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 G2 _ _ He).
  - apply creg_shift, creg_shift, creg_eval, GE.
  - exact (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ (creg_eval _ _ _ GE))).
Qed.
End Bound.

(** * Off the direction and the cofibration *)

(** The Kan predicate, given a composition off a trivial direction and off its
    cofibration: the others are its base and its tube. *)
Theorem gkan_of_off l A rho delta : cereg rho ->
  (forall Delta A' r r' a t b T B, gcom_prem l A rho delta Delta A' r r' a t b T B ->
    dsubst delta r <> dsubst delta r' -> ~ Semantics.sat delta a ->
    gl_one l A rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
      (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
      (ceval (com A r r' a T B) rho delta)) ->
  gkan l A rho delta.
Proof.
  intros G Off Delta A' r r' a t b T B H.
  destruct (dim_eqb (dsubst delta r) (dsubst delta r')) eqn:Eq.
  { exact (gcom_refl _ _ _ _ _ _ _ _ _ _ _ _ _ G H (proj1 (dim_eqb_spec _ _) Eq)). }
  assert (Er : dsubst delta r <> dsubst delta r').
  { intros E; rewrite (proj2 (dim_eqb_spec _ _) E) in Eq; discriminate. }
  destruct (decide [] (csubst delta a)) eqn:Ea.
  { exact (gcom_tube _ _ _ _ _ _ _ _ _ _ _ _ _ G H (proj1 (NbeStageCases.decide_csat _ _) Ea)). }
  apply (Off _ _ _ _ _ _ _ _ _ H Er).
  intros Sa; rewrite (proj2 (NbeStageCases.decide_csat _ _) Sa) in Ea; discriminate.
Qed.

(** * Examples *)

(** Along a trivial direction, a composition in the booleans is glued, as its base is. *)
Example gcom_refl_bool l rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l TBool rho delta Delta A' r r' a t b T B -> dsubst delta r = dsubst delta r' ->
  gl_one l TBool rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) (ceval (com TBool r r' a T B) rho delta).
Proof. intros G H Er; exact (gcom_refl _ _ _ _ _ _ _ _ _ _ _ _ _ G H Er). Qed.
