(** The function [coe_fun] (ComU.v) along a line of codes (GluingCodeLine.v) in C4's gluing family: at
    its type (GluingCoeFunTy.v), it is glued at every later stage ([gl_coe_fun]), given the Kan predicate
    at the level below, and tied to its value ([gtie_coe_fun]) by the completeness model's
    [cper_coe_fun]. Part (n4e6c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following GluingPiRules.v's [gsem_T_lam], at one closure instead of a rule's
    instance, and C4's NbeKanCoeFun.v, the same function in the completeness model. C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingCoeFunTy.
From Loquat.CartesianUniverses Require Import GluingPathConst GluingEquivTy NbeKanCoeFun GluingKanSigma NbeSemComplete Presupposition GluingEnvStage NbeKanLeftSubst NbeSimClo.
Import ListNotations.

(** * [coe_fun] *)

Lemma coe_body_subst1 b w r r' : tm_subst1 b (coe (TEl (tm_ren S w)) r r' (var 0)) = coe (TEl w) r r' b.
Proof.
  unfold tm_subst1, coe; cbn [tm_subst ty_subst scons]; f_equal; f_equal.
  rewrite tm_subst_ren; transitivity (tm_subst var w); [apply tm_subst_ext; intros n; reflexivity | apply tm_subst_id].
Qed.

Lemma ty_El_point_ren xi r u : ty_ren xi (TEl (tm_dsubst1 r u)) = TEl (tm_dsubst1 r (tm_ren xi u)).
Proof. cbn [ty_ren]; unfold tm_dsubst1; rewrite tm_dsubst_ren; reflexivity. Qed.

Section CoeFun.
Variables (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm) (q p : dim).
Hypotheses (G : cereg E) (H : gcode_line l j U E D Delta u)
  (GK : forall X rho delta, cereg rho -> gkan j X rho delta).

Local Notation q0 := (dsubst D q).
Local Notation p0 := (dsubst D p).
Local Notation X := (tm_dsubst1 q U).
Local Notation Y := (tm_dsubst1 p U).
Local Notation T1 := (TEl (tm_dsubst1 q0 u)).
Local Notation T2 := (ty_ren S (TEl (tm_dsubst1 p0 u))).

Let HD : wf_ctx [] Delta := gcl_ctx _ _ _ _ _ _ _ H.
Let Wl : wf_ty [] (dshift_ctx Delta) (TEl u) := gcl_wf_line _ _ _ _ _ _ _ H.
Let Tf : has_ty [] Delta (coe_fun u q0 p0) (TPi T1 T2) := coe_fun_typed [] Delta u q0 p0 Wl.
Let Pu s z : cper (TU j) (cenv_shift s E) (dscons z (dcomp s D)) (ctube U E D s z) (ctube U E D s z) :=
  gcl_per _ _ _ _ _ _ _ G H s z _ _.
Let Gx xi sigma : cereg (cenv_ren xi (cenv_shift sigma E)) := cereg_ren xi _ (cereg_shift sigma _ G).

(** The model's relation of [coe_fun] to itself. *)
Lemma gcf_per : cper (TPi (TEl X) (ty_ren S (TEl Y))) E D (ceval (coe_fun U q p) E D) (ceval (coe_fun U q p) E D).
Proof. exact (cper_coe_fun j U U E E D q q p p G G Pu eq_refl eq_refl). Qed.

(** A coerced argument, at the family's clause. *)
Lemma gcf_app xi Theta b x P Q :
  ren_ok xi Delta Theta -> wf_ctx [] Theta ->
  cper (TEl X) (cenv_ren xi (cenv_shift dvar E)) (dcomp dvar D) x x ->
  gl j (TEl X) (cenv_ren xi (cenv_shift dvar E)) (dcomp dvar D) Theta (ty_ren xi T1) b x ->
  gtie Theta (ty_ren xi T1) b x ->
  glu j (ty_ren S (TEl Y)) (ccons x (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D) P Q ->
  Q Theta (ty_subst1 b (ty_ren (up_ren xi) T2)) (app (tm_ren xi (coe_fun u q0 p0)) b)
    (capp (cren xi (ceval (coe_fun U q p) E D)) x).
Proof.
  intros Hxi Wt Hx Hb Hy Dq.
  pose proof (Gx xi dvar) as GX.
  pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
  pose proof (cereg_ccons _ _ Rx GX) as Gc.
  assert (Hxi' : ren_ok xi (dctx dvar Delta) Theta) by (rewrite dctx_id; exact Hxi).
  pose proof (gcode_line_later _ _ _ _ _ _ _ _ _ _ G H Hxi' Wt) as Hl0.
  assert (Ed : tm_dsubst (dup dvar) u = u) by exact (tm_dsubst_dscons_shift u).
  rewrite Ed in Hl0.
  assert (Eq0 : forall r, dsubst (dcomp dvar D) r = dsubst D r) by (intros r; exact (dsubst_seq _ _ r (dcomp_id_l D))).
  pose proof (gcode_line_wk _ _ _ _ _ _ _ x GX Rx Hl0) as Hw.
  pose proof (gcl_point_wk _ _ _ _ _ _ _ q x GX Hl0 Rx) as Cq.
  pose proof (gcl_point_wk _ _ _ _ _ _ _ p x GX Hl0 Rx) as Cp.
  rewrite Eq0 in Cq, Cp.
  assert (Pvar : ccof x (ceval (var 0) (ccons x (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D))).
  { exact (ccof_sym _ _ (ccof_var 0 _ _ Gc)). }
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GX Gc Cq) Hx) as Hx1.
  assert (Pb : cper (TEl (tm_ren S U)) (ccons x (cenv_ren xi (cenv_shift dvar E))) (dscons q0 (dcomp dvar D))
      (ceval (var 0) (ccons x (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D))
      (ceval (var 0) (ccons x (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D))).
  { exact (cper_l_ccof _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) Pvar (cper_r_ccof _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) Pvar Hx1)). }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GX Gc Cq (cper_r_ccof _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) Pvar Hx1) Hb) as Hb1.
  rewrite Nat.max_id, ty_El_point_ren in Hb1.
  rewrite ty_El_point_ren in Hy.
  pose proof (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ Gc) Pvar Hy) as Hy1.
  assert (KM : ckan_at j (TEl (tm_ren S U)) (TEl (tm_ren S U)) (ccons x (cenv_ren xi (cenv_shift dvar E)))
      (ccons x (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D)).
  { exact (cuniv_all_el j _ _ _ G G (ceq (dvar 0) (dvar 0)) U U (fun s0 z _ => Pu s0 z) xi dvar x x Rx Rx ltac:(cbn; reflexivity)). }
  pose proof (gcoe_line _ _ _ _ _ _ _ q p b (var 0) Gc Hw GK KM) as Gv.
  rewrite !Eq0 in Gv.
  specialize (Gv Hb1 Hy1 Pb).
  (* The target's closure. *)
  assert (C2 : cteq j (TEl (tm_ren S U)) (ccons x (cenv_ren xi (cenv_shift dvar E))) (dscons p0 (dcomp dvar D))
      (ty_ren S (TEl Y)) (ccons x (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D)).
  { apply (proj2 (cteq_ty_ren_r _ (TEl (tm_ren S U)) _ _ (TEl Y) S _ _ Gc Gc)).
    exact (cteq_sym _ _ _ _ _ _ _ GX Gc Cp). }
  (* The model's relations of the application and the coercion. *)
  destruct (gcf_self _ _ _ _ _ _ _ q p G H) as (R0 & D0).
  destruct (proj1 (cper_pi_iff _ _ _ _ _ _ _ _ G D0) gcf_per) as (_ & _ & F).
  pose proof (F xi dvar x x Hx) as P0.
  set (c := ceval (coe_fun U q p) E D) in *.
  set (t := coe (TEl (tm_ren S U)) q p (var 0)) in *.
  assert (Cw : ccof (capp (cren xi (comp_shift dvar c)) x) (ceval t (ccons x (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D))).
  { refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_app _ _ _ _ (comp_eq_later (coe_fun U q p) xi dvar E D G) (comp_eq_refl _))) _).
    exact (ccof_app_lam _ _ _ _ GX Rx). }
  assert (Ev : comp_eq (capp (cren xi (comp_shift dvar c)) x) (capp (cren xi c) x)).
  { apply comp_eq_app; [| apply comp_eq_refl].
    exact (comp_eq_ren xi _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ G))). }
  pose proof (creg_eval t _ (dcomp dvar D) Gc) as Rv.
  pose proof (cper_l_ccof _ _ _ _ _ _ Gc Rv Cw P0) as P1.
  pose proof (cper_r_ccof _ _ _ _ _ _ Gc Rv Cw P1) as Pv.
  pose proof (cper_r_eq _ _ _ _ _ _ Gc (creg_app _ _ (creg_ren _ _ (creg_eval _ _ _ G)) Rx) Ev P1) as Pc.
  pose proof (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gc Gc C2 Pv Gv) as Gy.
  pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ Gc Pc Dq Gy) as Ht.
  (* The term, up to [β]. *)
  rewrite ty_ren_up_shift, ty_subst1_shift, ty_El_point_ren, tm_ren_coe_fun.
  pose proof (gcl_wf_line _ _ _ _ _ _ _ Hl0) as Wlw.
  pose proof (wf_ty_dsubst1 [] _ _ q0 Wlw) as WA.
  pose proof (gl_typed _ _ _ _ _ _ _ _ Hb) as Tb; rewrite ty_El_point_ren in Tb.
  pose proof (E_app_beta _ _ _ _ _ _ WA (coe_body_typed [] Theta (tm_ren xi u) q0 p0 Wlw) Tb) as Eb.
  rewrite coe_body_subst1, ty_subst1_shift in Eb.
  refine (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ Dq Gc Ht _ (E_sym _ _ _ _ _ Eb)).
  exact (TE_refl _ _ _ (wf_ty_dsubst1 [] _ _ p0 Wlw)).
Qed.

(** [coe_fun] glued at the closure's stage. *)
Lemma gcf_one : gl_one j (TPi (TEl X) (ty_ren S (TEl Y))) E D Delta (TPi T1 T2) (coe_fun u q0 p0) (ceval (coe_fun U q p) E D).
Proof.
  pose proof (gcf_ty _ _ _ _ _ _ _ q p G H) as (P & Q & Dg & Hp).
  destruct (glu_pi_inv _ _ _ _ _ _ _ _ Dg) as (PA & EA & PB & EB & DA & DB & SP & SE).
  exists P, Q; split; [exact Dg |].
  destruct (proj1 (SP _ _) Hp) as (Ty & _).
  pose proof (gcl_point_tie _ _ _ _ _ _ _ G H q) as Yq.
  assert (Hf : gfam (TEl X) E D PA EA PB Delta T1 T2).
  { refine (gfam_of _ _ _ _ _ _ _ _ _ _ _ _ G DA DB (gty_rel_el _ _ _ _ _ _ G Yq) _ _).
    - exact (fun sigma xi Theta Hxi HT => gcf_part _ _ _ _ _ _ _ G H q sigma xi Theta Hxi HT).
    - intros sigma xi Theta Hxi HT b x Hx _ _; exact (gcf_fam _ _ _ _ _ _ _ q p G H sigma xi Theta b x Hxi HT Hx). }
  apply (proj2 (SE _ _ _ _)); split; [exact (conj (creg_eval _ _ _ G) (conj Tf Ty)) |].
  do 2 eexists; split; [exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Tf)) | split; [exact Hf |]].
  intros xi Theta Hxi Wt b x Hx Hb Hbt.
  exact (gcf_app xi Theta b x _ _ Hxi Wt Hx (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ G DA Hb) Hbt (DB xi dvar x Hx)).
Qed.

End CoeFun.

(** [coe_fun] glued at every later stage. *)
Theorem gl_coe_fun l j U E D Delta u q p : cereg E -> gcode_line l j U E D Delta u ->
  (forall X rho delta, cereg rho -> gkan j X rho delta) ->
  gl j (TPi (TEl (tm_dsubst1 q U)) (ty_ren S (TEl (tm_dsubst1 p U)))) E D Delta
    (TPi (TEl (tm_dsubst1 (dsubst D q) u)) (ty_ren S (TEl (tm_dsubst1 (dsubst D p) u))))
    (coe_fun u (dsubst D q) (dsubst D p)) (ceval (coe_fun U q p) E D).
Proof.
  intros G H GK s.
  pose proof (proj1 judg_dsubst _ _ (gcl_ctx _ _ _ _ _ _ _ H) s) as HT.
  pose proof (gcode_line_later _ _ _ _ _ _ _ (fun n => n) s (dctx s Delta) G H (ren_ok_id _) HT) as Hl.
  rewrite tm_ren_id in Hl.
  pose proof (cereg_shift s _ G) as Gs.
  pose proof (cereg_ren (fun n => n) _ Gs) as Gi.
  pose proof (gcf_one _ _ _ _ _ _ _ q p Gi Hl GK) as Hg.
  cbn [ty_dsubst tm_dsubst]; rewrite ty_dsubst_ren, tm_dsubst_coe_fun; cbn [ty_dsubst]; rewrite !tm_dsubst_dsubst1, !dsubst_comp.
  refine (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ Gi Gs (ceenv_ren_id _) (seq_refl _) (creg_shift _ _ (creg_eval _ _ _ G)) _ Hg).
  refine (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _)) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
Qed.

(** [coe_fun]'s tie: its term in the environment of the context against the closure's value. *)
Theorem gtie_coe_fun l j U E D Delta u q p : cereg E -> gcode_line l j U E D Delta u ->
  gtie Delta (TPi (TEl (tm_dsubst1 (dsubst D q) u)) (ty_ren S (TEl (tm_dsubst1 (dsubst D p) u))))
    (coe_fun u (dsubst D q) (dsubst D p)) (ceval (coe_fun U q p) E D).
Proof.
  intros G H tau xi Theta Hxi HT.
  pose proof (gcode_line_later _ _ _ _ _ _ _ _ _ _ G H Hxi HT) as Hl.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  rewrite ty_fun_later, tm_dsubst_coe_fun, tm_ren_coe_fun; cbn [ty_ren ty_dsubst]; rewrite !tm_point_later, !dsubst_comp.
  set (u1 := tm_ren xi (tm_dsubst (dup tau) u)) in *.
  set (Ex := cenv_ren xi (cenv_shift tau E)) in *.
  change (fun n => dsubst tau (D n)) with (dcomp tau D).
  set (Dx := dcomp tau D) in *.
  refine (cper_r_eq _ _ _ _ _ _ GT (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))) (comp_eq_sym _ _ (comp_eq_later _ _ _ _ _ G)) _).
  (* The closure's side at the identity stage. *)
  assert (Hu : forall s z, cper (TU j) (cenv_shift s (cenv_id Theta)) (dscons z (dcomp s dvar))
      (ctube u1 (cenv_id Theta) dvar s z) (ctube (tm_dsubst (dup Dx) U) Ex dvar s z)).
  { intros s z.
    pose proof (cereg_shift s _ GT) as GS.
    pose proof (cereg_shift s _ Gx) as GX.
    pose proof (cereg_cenv_ctx (dctx s Theta) (fun n => n)) as GI.
    pose proof (proj1 judg_dsubst _ _ HT s) as Ws.
    pose proof (gtie_id _ _ _ _ Ws (creg_eval _ _ _ GX) (gcl_tie _ _ _ _ _ _ _ Hl s z)) as Pt.
    pose proof (cper_env_stage s Theta _ _ HT (gcl_typed _ _ _ _ _ _ _ Hl s z)) as Pe.
    pose proof (cper_trans _ _ _ _ _ _ GI (cper_sym _ _ _ _ _ GI Pe) Pt) as P.
    apply (cper_univ_move _ (cenv_id (dctx s Theta)) dvar).
    refine (cper_r_sim _ _ _ _ _ _ GI (creg_eval _ _ _ GX) (csim_dsubst_at (dup Dx) U _ _) _).
    refine (cper_r_eq _ _ _ _ _ _ GI (creg_eval _ _ _ GX) (comp_eq_eval U _ _ _ _ (ceenv_refl _) _) _).
    2: refine (cper_l_eq _ _ _ _ _ _ GI (creg_eval _ _ _ GS) (comp_eq_eval u1 _ _ _ _ (ceenv_refl _) _) _).
    3: exact (cper_csim_r _ _ _ _ _ _ _ GI (creg_eval _ _ _ GS) (creg_eval _ _ _ GX) (csim_dsubst_at _ u1 _ dvar) (csim_refl _) P).
    - intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; rewrite dsubst_comp.
      apply (eq_trans (eq_sym (dsubst_seq _ _ (Dx i) (dcomp_id_r s)))); apply dsubst_ext; intros n; reflexivity.
    - intros [| i]; [exact (dcomp_id_l (dscons z s) 0) | exact (eq_trans (dcomp_id_l (dscons z s) (S i)) (eq_sym (dcomp_id_r s i)))]. }
  pose proof (cper_coe_fun j u1 (tm_dsubst (dup Dx) U) (cenv_id Theta) Ex dvar (dsubst Dx q) (dsubst Dx q) (dsubst Dx p) (dsubst Dx p) GT Gx Hu eq_refl eq_refl) as Pm.
  rewrite <- tm_dsubst_coe_fun in Pm.
  pose proof (cper_csim_r _ _ _ _ _ _ _ GT (creg_eval _ _ _ GT) (creg_eval _ _ _ Gx) (csim_refl _) (csim_dsubst_at Dx (coe_fun U q p) Ex dvar) Pm) as P1.
  exact (cper_r_eq _ _ _ _ _ _ GT (creg_eval _ _ _ Gx) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (dcomp_id_l Dx)) P1).
Qed.

(** * Examples *)

(** Along a trivial direction, [coe_fun] is tied to its value at the function type of one end. *)
Example gtie_coe_fun_here l j U E D Delta u q : cereg E -> gcode_line l j U E D Delta u ->
  gtie Delta (TPi (TEl (tm_dsubst1 (dsubst D q) u)) (ty_ren S (TEl (tm_dsubst1 (dsubst D q) u))))
    (coe_fun u (dsubst D q) (dsubst D q)) (ceval (coe_fun U q q) E D).
Proof. intros G H; exact (gtie_coe_fun _ _ _ _ _ _ _ q q G H). Qed.
