(** [glue_to_fiber] in C4's gluing family (Gluing.v): given [gequiv_point] (GluingEquivPoint.v), where
    the cofibration holds, an element glued and tied at [T] whose [unglue] is the point has its
    [glue_to_fiber] glued and tied in the fiber over the point, to the value of [glue_to_fiber]
    ([gl_glue_to_fiber], [gtie_glue_to_fiber]), and related there to itself in the model
    ([cper_glue_to_fiber_at]). Part (n4e5c4c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingFiberAt.v (CartesianCircle), [rglued_glue_to_fiber_eval].
    Departures: C3 reads the element at the type's shape, here its clauses at a Σ and at a path type
    are read through the type's parts (GluingElParts.v); the tie, which C3 has no notion of, is the model's
    [cper_glue_to_fiber] at the stage of the instance.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingEquivPoint.
From Loquat.CartesianUniverses Require Import GluingElParts GluingGlueStage GluingKanPathEnd GluingPiParts GluingReflectSigma
  NbeKanIcomFib NbePlam NbeRenLaws NbeSemComplete Presupposition.
Import ListNotations.

(** * Where the cofibration holds *)

Section Fiber.
Variables (l : nat) (a a1 : cof) (T B : ty) (f v u : tm) (Tc Bc : ty) (Fc Vc U : tm) (E0 : cenv) (D0 : stage) (Gamma : list ty).
Hypotheses (Gr : cereg E0) (H : gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma)
  (Ha : decide [] (csubst D0 a) = true) (Ha1 : entails [] a1)
  (Tu : has_ty [] Gamma u (TGlue a1 T f B))
  (Gu : gl l Tc E0 D0 Gamma T u (ceval U E0 D0)) (Yu : gtie Gamma T u (ceval U E0 D0))
  (PU : cper Tc E0 D0 (ceval U E0 D0) (ceval U E0 D0))
  (Ev : tm_eq [] Gamma (unglue a1 f u) v B)
  (PE : cper Bc E0 D0 (ceval (unglue a Fc U) E0 D0) (ceval Vc E0 D0)).

Let Tv : has_ty [] Gamma v B := gl_typed _ _ _ _ _ _ _ _ (gep_v _ _ _ _ _ _ _ _ _ _ _ _ H).
Let Wd : wf_ctx [] Gamma := has_ty_wf_ctx _ _ _ _ Tu.
Let Wg : wf_ty [] Gamma (TGlue a1 T f B) := has_ty_wf_ty _ _ _ _ Tu.
Let RU : creg (ceval U E0 D0) := creg_eval _ _ _ Gr.
Let RW : creg (ceval (unglue a Fc U) E0 D0) := creg_eval _ _ _ Gr.
Let Eu : tm_eq [] Gamma (unglue a1 f u) (app (equiv_fun f) u) B := E_unglue_face _ _ _ _ _ _ _ Tu Ha1.
Let Tf : has_ty [] Gamma (glue_to_fiber a1 f u) (hfiber T B (equiv_fun f) v) :=
  has_ty_glue_to_fiber _ _ _ _ _ _ _ _ Wg Ha1 Tu Tv Ev.
Let Hfc : cteq l (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 :=
  cteq_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ Gr H _ _ _ (kreach_refl _ _ _).
Let HT0 : cteq l Tc E0 D0 Tc E0 D0 := gep_reach_T _ _ _ _ _ _ _ _ _ _ _ _ Gr H _ _ _ (kreach_refl _ _ _).
Let HB0 : cteq l Bc E0 D0 Bc E0 D0 := gep_reach_B _ _ _ _ _ _ _ _ _ _ _ _ Gr H _ _ _ (kreach_refl _ _ _).

(** The [unglue] is the function at the element. *)
Theorem gl_unglue_on : gl l Bc E0 D0 Gamma B (unglue a1 f u) (ceval (unglue a Fc U) E0 D0).
Proof.
  pose proof (gl_app_const _ _ _ _ _ _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) Wd
    (fun s => gep_reach_B _ _ _ _ _ _ _ _ _ _ _ _ Gr H _ _ _ (kreach_shift _ _ _ _ _ _ _ (kreach_refl _ _ _)))
    (gep_fun_per _ _ _ _ _ _ _ _ _ _ _ _ Gr H) PU (gep_fun_gl _ _ _ _ _ _ _ _ _ _ _ _ Gr H) Gu Yu (gep_B _ _ _ _ _ _ _ _ _ _ _ _ H)) as Ga.
  pose proof (cper_fun_app _ _ _ _ _ _ _ _ Gr (gep_fun_per _ _ _ _ _ _ _ _ _ _ _ _ Gr H) PU) as Pa.
  pose proof (cper_r_ccof _ _ _ _ _ _ Gr RW (ccof_unglue_fun _ _ _ _ _ Gr Ha) Pa) as Pb.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr HB0 Pb Ga) as Gb; rewrite Nat.max_id in Gb.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr Gb (tm_eq_ty_refl _ _ _ _ Eu) (E_sym _ _ _ _ _ Eu)).
Qed.

Theorem gtie_unglue_on : gtie Gamma B (unglue a1 f u) (ceval (unglue a Fc U) E0 D0).
Proof.
  pose proof (has_ty_wf_ty _ _ _ _ (T_fst _ _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ (gep_f _ _ _ _ _ _ _ _ _ _ _ _ H)))) as WF.
  destruct (wf_pi_inv _ _ _ _ WF) as (_ & WB).
  pose proof (gtie_app _ _ _ _ _ _ _ _ WB (gl_typed _ _ _ _ _ _ _ _ Gu) (TE_refl _ _ _ WF) (creg_eval _ _ _ Gr) RU
    (gep_fun_tie _ _ _ _ _ _ _ _ _ _ _ _ Gr H) Yu) as Ya.
  rewrite ty_subst1_shift in Ya.
  refine (gtie_ccof _ _ _ _ _ RW (ccof_unglue_fun _ _ _ _ _ Gr Ha) _).
  exact (gtie_conv _ _ _ _ _ _ (tm_eq_ty_refl _ _ _ _ Eu) (E_sym _ _ _ _ _ Eu) Ya).
Qed.

(** The value, in the model. *)
Theorem cper_glue_to_fiber_at : cper (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 (ceval (glue_to_fiber a Fc U) E0 D0)
  (ceval (glue_to_fiber a Fc U) E0 D0).
Proof.
  apply (cper_glue_to_fiber l); [exact Gr | exact Gr | exact Ha | exact Ha | exact Hfc |
    exact (gep_fun_per _ _ _ _ _ _ _ _ _ _ _ _ Gr H) | exact PU | | exact PE | exact PE].
  intros sigma; exact (cper_eval_stage _ _ _ _ _ _ Gr (cper_refl _ _ _ _ _ Gr PE)).
Qed.

(** The path's instance at a dimension is the [unglue]. *)
Lemma papp_snd_glue_to_fiber r : tm_eq [] Gamma (papp (snd (glue_to_fiber a1 f u)) r) (unglue a1 f u) B.
Proof.
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ Wg Ha1 Tu Tv Ev) as (_ & _ & _ & Hp).
  pose proof (fiber_snd_eq _ _ _ _ _ _ _ _ _ Wg Ha1 Tu Tv Ev (Typing.E_refl _ _ _ _ Tf)) as Es.
  pose proof (E_papp _ _ _ _ _ _ _ _ _ Es (Entailment.E_refl _ r)) as E1.
  pose proof (E_path_beta _ _ _ _ _ _ r Hp (has_ty_dshift _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eu)))) as E2.
  rewrite tm_dsubst1_shift, ty_dsubst1_shift in E2; rewrite ty_dsubst1_shift in E1.
  exact (E_trans _ _ _ _ _ _ E1 E2).
Qed.

(** The second component's value at a dimension, in the model, at a renaming. *)
Lemma cper_fiber_line xi x r : cper Tc (cenv_ren xi (cenv_shift dvar E0)) (dcomp dvar D0) x x ->
  comp_eq x (cren xi (cfst (ceval (glue_to_fiber a Fc U) E0 D0))) ->
  let Ex := cenv_ren xi (cenv_shift dvar E0) in
  let X := cren xi (csnd (ceval (glue_to_fiber a Fc U) E0 D0)) in
  let Lc := ty_dshift (ty_ren S Bc) in
  cper Lc (cenv_shift dvar (ccons x Ex)) (dscons r (dcomp dvar (dcomp dvar D0)))
    (ceval (unglue a Fc U) Ex (dcomp dvar D0)) (cpapp X r).
Proof.
  intros Hx Ec Ex X Lc.
  pose proof cper_glue_to_fiber_at as Pc.
  assert (Gx : cereg Ex) by (apply cereg_ren, cereg_shift, Gr).
  assert (Gc : cereg (ccons x Ex)) by (apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Hx)) | exact Gx]).
  pose proof (cereg_shift dvar _ Gc) as Gd.
  unfold hfiber in Pc.
  pose proof (proj2 (cper_sigma_ren _ _ _ _ _ xi Gr Pc) x Hx Ec) as Ps.
  pose proof (comp_eq_eval_ren (glue_to_fiber a Fc U) xi _ D0 Gr) as Ee.
  unfold glue_to_fiber in Ee |- *.
  set (P' := plam (tm_dshift (unglue a Fc U))) in *.
  assert (Cs : ccof (cren xi (csnd (ceval (pair U P') E0 D0))) (ceval P' Ex (dcomp dvar D0))).
  { refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_trans _ _ _ (comp_eq_ren_snd _ _) (comp_eq_snd _ _ Ee)))
      (ccof_snd_pair _ _ _ _ Gx)). }
  pose proof (cper_r_ccof _ _ _ _ _ _ Gc (creg_eval _ _ _ Gx) Cs Ps) as Pr.
  pose proof Pr as (k & R & Dt & _).
  pose proof (proj1 (proj2 (proj2 (proj1 (cper_path_iff _ _ _ _ _ _ _ _ _ Gc Dt) Pr))) dvar r) as Pl.
  destruct (cper_reg _ _ _ _ _ Pr) as (RX & RP).
  assert (RXp : creg (cpapp X r)) by (apply creg_papp, RX).
  assert (RPp : creg (cpapp (ceval P' Ex (dcomp dvar D0)) r)) by (apply creg_papp, RP).
  apply (cper_l_eq _ _ _ _ _ _ Gd RXp (comp_eq_papp _ _ r (comp_eq_shift_dvar _ RX))) in Pl.
  apply (cper_r_eq _ _ _ _ _ _ Gd RPp (comp_eq_papp _ _ r (comp_eq_shift_dvar _ RP))) in Pl.
  pose proof (cper_r_ccof _ _ _ _ _ _ Gd (creg_eval _ _ _ Gx) (ccof_papp_plam _ _ _ r Gx) Pl) as Pm.
  apply cper_sym in Pm; [| exact Gd].
  exact (proj1 (cper_l_dsubst _ _ _ _ _ _ _ _ _ Gd Gx RXp (dshift_seq _ _)) Pm).
Qed.

(** At this stage. *)
Theorem gfib_el : exists P Q, glu l (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 P Q /\
  Q Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a1 f u) (ceval (glue_to_fiber a Fc U) E0 D0).
Proof.
  destruct (gfiber_point _ _ _ _ _ _ _ _ _ _ _ _ Gr H) as (P & Q & D & Hp).
  exists P, Q; split; [exact D |].
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ Wg Ha1 Tu Tv Ev) as (HT & HP & HuT & Hpl).
  pose proof cper_glue_to_fiber_at as Pf.
  refine (gl_sigma_el _ _ _ _ _ _ _ _ _ _ _ Gr D Hp Tf Pf _ _).
  - (* The first component. *)
    exists T.
    assert (G0 : cereg (cenv_ren (fun n => n) (cenv_shift dvar E0))) by (apply cereg_ren, cereg_shift, Gr).
    assert (Pc : cper Tc E0 D0 (ceval U E0 D0) (cfst (ceval (glue_to_fiber a Fc U) E0 D0)))
      by exact (cper_r_ccof _ _ _ _ _ _ Gr (creg_fst _ (creg_eval _ _ _ Gr)) (ccof_sym _ _ (ccof_fst_pair _ _ _ _ Gr)) PU).
    pose proof (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr HT0 Pc (gl_one_of_gl _ _ _ _ _ _ _ _ Gr RU Gu)) as G1.
    rewrite <- hfiber_path_ty in Hpl.
    pose proof (E_fst_beta _ _ _ _ _ _ HT HP HuT Hpl) as Ef.
    refine (gl_one_conv _ _ _ _ _ _ _ _ _ _ _ (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ Gr G0 (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr))
      (seq_sym _ _ (dcomp_id_l _)) (creg_fst _ (creg_eval _ _ _ Gr)) (comp_eq_refl _) G1) (TE_refl _ _ _ HT) (E_sym _ _ _ _ _ Ef)).
    exact G0.
  - (* The second component, at each renaming. *)
    intros xi Theta Hxi HW x Hx Ex PC EC Z DC PZ TZ.
    set (E1 := cenv_ren xi (cenv_shift dvar E0)) in *.
    assert (Gx : cereg E1) by (apply cereg_ren, cereg_shift, Gr).
    assert (Gc : cereg (ccons x E1)) by (apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Hx)) | exact Gx]).
    pose proof (proj2 (cper_sigma_ren _ _ _ _ _ xi Gr Pf) x Hx Ex) as Ps.
    refine (gl_path_el _ _ _ _ _ _ _ _ _ _ _ _ Gc DC PZ TZ Ps _).
    intros r; exists (ty_ren xi B).
    assert (H0 : ren_ok xi (dctx dvar Gamma) Theta) by (rewrite dctx_id; exact Hxi).
    pose proof (gl_later _ _ _ _ _ _ _ _ dvar xi Theta Gr H0 HW gl_unglue_on) as G1.
    rewrite ty_dsubst_id, tm_dsubst_id in G1.
    pose proof (gl_one_of_gl _ _ _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) G1) as G2.
    pose proof (gep_reach_B _ _ _ _ _ _ _ _ _ _ _ _ Gr H _ _ _ (kreach_ren1 _ _ _ xi dvar)) as HBx.
    assert (C : cteq l Bc E1 (dcomp dvar D0) (ty_ren S Bc) (ccons x E1) (dcomp dvar D0))
      by (apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gx Gc)); exact HBx).
    pose proof (cereg_shift dvar _ Gc) as Gd.
    pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gx Gc Gx Gd (ceenv_refl _) (seq_refl _) (ceenv_sym _ _ (ceenv_shift_dvar _ Gc))
      (dscons_seq _ _ _ (seq_sym _ _ (dcomp_id_l _))) (cteq_const_line _ _ _ _ _ _ r Gx Gc C)) as C1.
    pose proof (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gx Gd C1 (cper_fiber_line xi x r Hx Ex) G2) as G3.
    pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HW (papp_snd_glue_to_fiber r)) as Er; cbn [tm_ren] in Er.
    exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ Gd G3 (tm_eq_ty_refl _ _ _ _ Er) (E_sym _ _ _ _ _ Er)).
Qed.

(** The tie, at the instance's stage, where the model's [cper_glue_to_fiber] reads both sides. *)
Theorem gtie_glue_to_fiber : gtie Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a1 f u) (ceval (glue_to_fiber a Fc U) E0 D0).
Proof.
  intros tau xi Delta Hxi HD.
  set (Ex := cenv_ren xi (cenv_shift tau E0)); set (D1 := dcomp tau D0).
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  assert (Gx : cereg Ex) by (apply cereg_ren, cereg_shift, Gr).
  (* A tie at the instance, with the closure's term at the stage. *)
  assert (Rd : forall Y y t, gtie Gamma Y y (ceval t E0 D0) ->
    cper (ty_ren xi (ty_dsubst tau Y)) (cenv_id Delta) dvar (ceval (tm_ren xi (tm_dsubst tau y)) (cenv_id Delta) dvar)
      (ceval (tm_dsubst D1 t) Ex dvar)).
  { intros Y y t Hy.
    pose proof (gtie_id _ _ _ _ HD (creg_eval _ _ _ Gx) (gtie_later_eval _ _ _ _ _ _ tau xi Delta Gr Hxi Hy)) as R.
    exact (proj2 (cper_r_dsubst _ _ _ _ _ _ _ dvar D1 GE Gx (creg_eval _ _ _ GE) (dcomp_id_l _)) R). }
  pose proof (Rd _ _ _ gtie_unglue_on) as R1.
  pose proof (Rd _ _ _ (gtie_conv _ _ _ _ _ _ (tm_eq_ty_refl _ _ _ _ Ev) Ev gtie_unglue_on)) as R2.
  pose proof (Rd _ _ _ (gep_fun_tie _ _ _ _ _ _ _ _ _ _ _ _ Gr H)) as R3; rewrite ty_fun_later in R3.
  destruct (proj1 (gty_rel_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ Gr H) tau xi Delta Hxi HD) as (k & C).
  rewrite ty_dsubst_hfiber, ty_ren_hfiber in C |- *.
  rewrite tm_dsubst_glue_to_fiber, tm_ren_glue_to_fiber.
  refine (cper_r_eq _ _ _ _ _ _ GE (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ Gr))) (comp_eq_sym _ _ (comp_eq_later _ xi tau E0 D0 Gr)) _).
  refine (proj1 (cper_r_dsubst _ _ _ _ _ D1 Ex dvar D1 GE Gx (creg_eval _ _ _ GE) (dcomp_id_l _)) _).
  rewrite tm_dsubst_glue_to_fiber.
  refine (cper_glue_to_fiber k (csubst tau a1) (ty_ren xi (ty_dsubst tau T)) (tm_ren xi (tm_dsubst tau f)) (ty_ren xi (ty_dsubst tau B))
    (tm_ren xi (tm_dsubst tau v)) (csubst D1 a) (tm_dsubst D1 Fc) (tm_ren xi (tm_dsubst tau u)) (tm_dsubst D1 U) (cenv_id Delta) Ex dvar
    GE Gx _ _ (cteq_refl _ _ _ _ _ _ _ GE Gx C) R3 (Rd _ _ _ Yu) _ _ (cper_sym _ _ _ _ _ GE R2)).
  - rewrite csubst_id; exact (decide_dsubst tau _ (decide_complete _ _ Ha1)).
  - rewrite csubst_id; exact (decide_later _ _ tau Ha).
  - intros sigma; pose proof (cereg_shift sigma _ GE) as Gs.
    exact (cper_ext _ _ _ _ _ _ _ Gs (comp_eq_shift_eval sigma _ _ _ GE) (comp_eq_shift_eval sigma _ _ _ Gx)
      (creg_eval _ _ _ Gs) (creg_eval _ _ _ (cereg_shift sigma _ Gx)) (cper_shift _ _ _ _ _ sigma GE R1)).
  - exact (cper_trans _ _ _ _ _ _ GE R1 (cper_sym _ _ _ _ _ GE R2)).
Qed.

End Fiber.

(** * At every stage *)

Theorem gl_glue_to_fiber l a a1 T B f v u Tc Bc Fc Vc U E0 D0 Gamma : cereg E0 ->
  gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma ->
  decide [] (csubst D0 a) = true -> entails [] a1 -> has_ty [] Gamma u (TGlue a1 T f B) ->
  gl l Tc E0 D0 Gamma T u (ceval U E0 D0) -> gtie Gamma T u (ceval U E0 D0) ->
  cper Tc E0 D0 (ceval U E0 D0) (ceval U E0 D0) ->
  tm_eq [] Gamma (unglue a1 f u) v B ->
  cper Bc E0 D0 (ceval (unglue a Fc U) E0 D0) (ceval Vc E0 D0) ->
  gl l (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a1 f u)
    (ceval (glue_to_fiber a Fc U) E0 D0).
Proof.
  intros G H Ha Ha1 Tu Gu Yu PU Ev PE sigma.
  pose proof (cereg_shift sigma _ G) as Gs.
  destruct (gfib_el l a (csubst sigma a1) (ty_dsubst sigma T) (ty_dsubst sigma B) (tm_dsubst sigma f) (tm_dsubst sigma v)
    (tm_dsubst sigma u) Tc Bc Fc Vc U (cenv_shift sigma E0) (dcomp sigma D0) (dctx sigma Gamma) Gs
    (gep_stage _ _ _ _ _ _ _ _ _ _ _ _ sigma G H) (decide_later _ _ sigma Ha)
    (decide_sound _ _ (decide_dsubst sigma _ (decide_complete _ _ Ha1)))
    (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Tu sigma)
    (gl_eval_stage _ _ _ _ _ _ _ _ sigma G Gu) (gtie_eval_stage _ _ _ _ _ _ sigma G Yu)
    (cper_eval_stage _ _ _ _ _ sigma G PU)
    (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Ev sigma)
    (cper_eval_stage _ _ _ _ _ sigma G PE)) as (P & Q & D & He).
  exists P, Q; split; [exact D |].
  rewrite ty_dsubst_hfiber, tm_dsubst_glue_to_fiber.
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D Gs (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) He).
Qed.

(** * Examples *)

(** At the booleans, [glue_to_fiber] of an element is glued in the fiber over its [unglue]. *)
Example gl_glue_to_fiber_bool l a a1 T B f v u Fc Vc U E0 D0 Gamma : cereg E0 ->
  gequiv_point l T B f v TBool TBool Fc Vc E0 D0 Gamma ->
  decide [] (csubst D0 a) = true -> entails [] a1 -> has_ty [] Gamma u (TGlue a1 T f B) ->
  gl l TBool E0 D0 Gamma T u (ceval U E0 D0) -> gtie Gamma T u (ceval U E0 D0) ->
  cper TBool E0 D0 (ceval U E0 D0) (ceval U E0 D0) ->
  tm_eq [] Gamma (unglue a1 f u) v B ->
  cper TBool E0 D0 (ceval (unglue a Fc U) E0 D0) (ceval Vc E0 D0) ->
  gl l (hfiber TBool TBool (equiv_fun Fc) Vc) E0 D0 Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a1 f u)
    (ceval (glue_to_fiber a Fc U) E0 D0).
Proof. intros; eapply gl_glue_to_fiber; eassumption. Qed.
