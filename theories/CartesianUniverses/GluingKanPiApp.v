(** An application in C4's gluing family: a function glued at Π applied, under a
    renaming, to an argument glued at the domain and tied to its computation
    ([gl_fun_app]), and an evaluated application under [ren S] against its reading as
    [capp], in [cper] ([pf_app_cper]) and in a tie ([pf_app_tie]). Part (n4e4c2a) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPi.v (CartesianCircle), whose
    [glued_app_at] and [glued_pi_base_at] these are. Departures: the function's parts are
    the clause at Π's, read at the function's own stage, the argument's type is related
    to the domain's by [tyof_unique], and the computations are related by [cper] and
    ties rather than read at each fuel.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanStage.
From Loquat.CartesianUniverses Require Import NbeSimDir.
Import ListNotations.

(** * An application in gluing *)

(** A function glued at Π, applied under a renaming to an argument glued at the domain
    and tied to its computation. *)
Theorem gl_fun_app l A1 B1 rho delta Gamma Tf f F xi Delta Y u c : cereg rho -> creg F ->
  gl l (TPi A1 B1) rho delta Gamma Tf f F ->
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  cper A1 (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) c c ->
  gl l A1 (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) Delta Y u c -> gtie Delta Y u c ->
  exists T2, gl l B1 (ccons c (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta) Delta
    (ty_subst1 u (ty_ren (up_ren xi) T2)) (app (tm_ren xi f) u) (capp (cren xi F) c).
Proof.
  intros Gr RF H Hxi HD Pc Gu Tu.
  destruct (H dvar) as (P & E & D & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) D) as D1.
  pose proof (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 Gr RF (comp_eq_shift_dvar _ RF) He) as He1.
  destruct (glu_pi_inv _ _ _ _ _ _ _ _ D1) as (PA & EA & PB & EB & DA & DB & _ & SE).
  destruct (proj1 (SE _ _ _ _) He1) as (_ & T1 & T2 & _ & Hf & _).
  exists T2.
  assert (Gx : cereg (cenv_ren xi (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (H0 : ren_ok xi (dctx dvar Gamma) Delta) by (rewrite dctx_id; exact Hxi).
  pose proof (proj1 (proj2 Hf dvar xi Delta H0 HD)) as H1; rewrite ty_dsubst_id in H1.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gx (ceenv_refl _) (seq_refl _) (gl_tyof _ _ _ _ _ _ _ _ Gx Gu)
    (glu_tyof _ _ _ _ _ _ _ (DA _ dvar) Gx _ _ H1)) as EY.
  pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ Gx Gu EY (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Gu))) as Gu1.
  exact (gl_pi_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr RF DA DB Hf H xi Delta Hxi HD u c Pc
    (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ Gr DA Gu1) (gtie_ty _ _ _ _ _ EY Tu)).
Qed.

(** * Applications *)

(** An evaluated application under [ren S] and its reading as [capp]. *)
Lemma pf_app_cper Y rho0 delta0 u w E D F W d : cereg rho0 -> cereg E -> creg F -> creg W ->
  comp_eq (ceval u (fun k => E (S k)) D) F -> comp_eq (ceval w E D) W ->
  cper Y rho0 delta0 (ceval (app (tm_ren S u) w) E D) d -> cper Y rho0 delta0 (capp F W) d.
Proof.
  intros G0 GE RF RW EF EW P.
  destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  assert (Rc : creg (capp (ceval u (fun k => E (S k)) D) (ceval w E D)))
    by (apply creg_app; apply creg_eval; [intros k; apply GE | exact GE]).
  apply (cper_l_ccof _ _ _ _ (capp (ceval (tm_ren S u) E D) (ceval w E D)) _ G0 (creg_app _ _ (creg_eval _ _ _ GE) (creg_eval _ _ _ GE))
    (ccof_eval_app _ _ _ _ GE)) in P.
  refine (cper_l_eq _ _ _ _ _ _ G0 (creg_app _ _ RF RW) (comp_eq_app _ _ _ _ EF EW)
    (cper_csim_r _ _ _ _ _ _ _ G0 Rc Rd _ (csim_refl _) P)).
  intros m s; apply (proj1 (proj2 (proj2 (proj2 (eval_sim m))))); [apply eval_ren_sim | apply vsim_refl].
Qed.

Lemma pf_app_tie Gamma Z v u w E D F W : cereg E ->
  comp_eq F (ceval u (fun k => E (S k)) D) -> comp_eq W (ceval w E D) ->
  gtie Gamma Z v (capp F W) -> gtie Gamma Z v (ceval (app (tm_ren S u) w) E D).
Proof.
  intros GE EF EW P.
  apply (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_eval_app _ _ _ _ GE))).
  apply (gtie_ext _ _ _ _ _ (creg_app _ _ (creg_eval _ _ _ ltac:(intros k; apply GE)) (creg_eval _ _ _ GE))
    (comp_eq_app _ _ _ _ EF EW)) in P.
  refine (gtie_csim _ _ _ _ _ (creg_app _ _ (creg_eval _ _ _ GE) (creg_eval _ _ _ GE)) _ P).
  intros m s; apply (proj1 (proj2 (proj2 (proj2 (eval_sim m))))); [apply eval_ren_sim | apply vsim_refl].
Qed.

Lemma gl_one_of_gl l Y rho0 delta0 Gamma Z u c : cereg rho0 -> creg c ->
  gl l Y rho0 delta0 Gamma Z u c -> gl_one l Y rho0 delta0 Gamma Z u c.
Proof.
  intros G0 Rc Hg; destruct (Hg dvar) as (P & E & D & Hp).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hp.
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G0) G0 (ceenv_shift_dvar _ G0) (dcomp_id_l _) D) as D1.
  exists P, E; split; [exact D1 |].
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 G0 Rc (comp_eq_shift_dvar _ Rc) Hp).
Qed.

(** * Examples *)

Example gl_fun_app_bool l B1 rho delta Gamma Tf f F xi Delta Y u c : cereg rho -> creg F ->
  gl l (TPi TBool B1) rho delta Gamma Tf f F ->
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  cper TBool (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) c c ->
  gl l TBool (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) Delta Y u c -> gtie Delta Y u c ->
  exists T2, gl l B1 (ccons c (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta) Delta
    (ty_subst1 u (ty_ren (up_ren xi) T2)) (app (tm_ren xi f) u) (capp (cren xi F) c).
Proof. apply gl_fun_app. Qed.
