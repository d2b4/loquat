(** The coercion [coe_is_equiv] (ComU.v) along a line of codes (GluingCodeLine.v) in C4's gluing family:
    its base, the identity equivalence of the line's source, is glued at the line's type there
    ([gl_id_base], from GluingIdEquiv.v's [gsem_id_is_equiv] at a glued substitution of the source) and
    tied to its value ([gtie_id_base]); the line is valid ([is_equiv_line_valid]); and the coercion is glued at every later stage ([gl_coe_is_equiv]),
    given the Kan predicate at the level below, and tied to its value ([gtie_coe_is_equiv]) by the
    completeness model's [cper_coe_is_equiv_line]. Part (n4e6c3) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeKanCoeIsEquiv.v, the same coercion in the completeness model,
    and GluingCoeFun.v's [gl_coe_fun] and [gtie_coe_fun]. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingIsEquivLine.
From Loquat.CartesianUniverses Require Import GluingEquivCodes GluingIdEquiv GluingPathConst NbeKanCoeIsEquiv NbeSemIdEquiv GluingTieUnglue GluingKanStage NbeSemComplete Presupposition.
Import ListNotations.

(** A cofibration that holds at every stage, for the model's lemmas, which read a line where one holds. *)
Local Notation a0 := (ceq (dvar 0) (dvar 0)).

Lemma sat_a0 s : Semantics.sat s a0.
Proof. cbn; reflexivity. Qed.

Section Base.
Variables (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm) (q : dim).
Hypotheses (G : cereg E) (H : gcode_line l j U E D Delta u)
  (GK : forall X rho delta, cereg rho -> gkanv j X rho delta).

Local Notation q0 := (dsubst D q).
Local Notation X := (tm_dsubst1 q U).
Local Notation x0 := (tm_dsubst1 q0 u).
Local Notation cX := (ceval X E D).
Local Notation L := (is_equiv_line U q).
Local Notation L0 := (is_equiv_line u q0).
Local Notation A0 := (is_equiv (TEl (var 0)) (TEl (var 0)) id_fun).
Local Notation B := (id_is_equiv (TEl X)).
Local Notation b := (id_is_equiv (TEl x0)).
Local Notation c0 := (ceval (id_is_equiv (TEl (var 0))) (ccons cX E) D).

Let HD : wf_ctx [] Delta := gcl_ctx _ _ _ _ _ _ _ H.
Let G1 : cereg (ccons cX E) := cereg_ccons _ _ (creg_eval _ _ _ G) G.
Let HG1 : wf_ctx [] [TU j] := C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _)).
Let W0 : wf_ty [] [TU j] (TEl (var 0)) := W_El _ _ _ _ (T_var _ _ _ _ HG1 (in_here _ _)).
Let Wl : wf_ty [] (dshift_ctx Delta) (TEl u) := gcl_wf_line _ _ _ _ _ _ _ H.
Let Pu s z (_ : Semantics.sat (dcomp s D) a0) : cper (TU j) (cenv_shift s E) (dscons z (dcomp s D)) (ctube U E D s z) (ctube U E D s z) :=
  gcl_per _ _ _ _ _ _ _ G H s z _ _.
Let Ytx : gtie Delta (TU j) x0 cX := gcl_point_tie _ _ _ _ _ _ _ G H q.

Let genv_src : genv [] [TU j] Delta (scons x0 var) (ccons cX E) D :=
  genv_one_code l j X E D Delta x0 G HD Ytx (fun rho Gr => gcl_point_any _ _ _ _ _ _ _ G H q rho D Gr).

(** The identity equivalence's type equals the line's at its source. *)
Lemma ty_eq_id_line : ty_eq [] Delta (is_equiv (TEl x0) (TEl x0) id_fun) (ty_dsubst1 q0 L0).
Proof.
  rewrite ty_dsubst1_is_equiv_line.
  pose proof (wf_ty_dsubst1 [] Delta (TEl u) q0 Wl) as HA; cbn [ty_dsubst1 ty_dsubst] in HA.
  apply is_equiv_eq_fun; [exact HA | exact HA | exact (id_fun_typed _ _ _ HA) |].
  exact (E_sym _ _ _ _ _ (coe_fun_refl [] Delta u q0 q0 Wl (Entailment.E_refl _ _))).
Qed.

(** The generic identity equivalence's value against the closure's. *)
Let Pid : cper A0 (ccons cX E) D c0 (ceval B E D).
Proof.
  refine (cper_id_is_equiv j _ _ _ _ _ G1 G _).
  exact (cper_l_ccof _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_var 0 _ _ G1)) (gcl_point_per _ _ _ _ _ _ _ G H q _ _)).
Qed.

Theorem gtie_id_base : gtie Delta (ty_dsubst1 q0 L0) b (ceval B E D).
Proof.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ (id_is_equiv_typed _ _ _ W0) genv_src) as Y.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ (id_fun_typed _ _ _ W0) genv_src) as Yf.
  rewrite ty_dsubst_is_equiv, ty_subst_is_equiv, tm_dsubst_id_is_equiv, tm_subst_id_is_equiv in Y.
  cbn [ty_dsubst tm_dsubst ty_subst tm_subst scons id_fun ty_ren tm_ren] in Y, Yf.
  refine (gtie_ty _ _ _ _ _ ty_eq_id_line (gtie_along _ _ A0 (ccons cX E) D _ _ _ G1 _ Pid Y)).
  refine (gty_rel_is_equiv j (var 0) (var 0) id_fun (ccons cX E) D Delta x0 x0 id_fun G1 _ _ Yf);
    exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_var 0 _ _ G1)) Ytx).
Qed.

(** The line at its source, at every later stage. *)
Lemma gty_line_src : gty j L E (dscons q0 D) Delta (ty_dsubst1 q0 L0).
Proof.
  intros s; destruct (gty_one_is_equiv_line _ _ _ _ _ _ _ q G H s (dsubst s q0) GK) as (P & Q & Dg & Hp).
  exists P, Q; split.
  - refine (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _) _ Dg).
    intros [| i]; reflexivity.
  - rewrite (ty_dsubst_at s _ q0 L0 eq_refl); exact Hp.
Qed.

(** The base related to itself at the line's source. *)
Lemma cper_id_base_line : cper L E (dscons q0 D) (ceval B E D) (ceval B E D).
Proof. exact (cper_id_base j q q a0 U U E E D G G eq_refl Pu (sat_a0 D)). Qed.

(** The identity equivalence at a glued substitution of the source, moved to the line's closure. *)
Theorem gl_id_base : gl j L E (dscons q0 D) Delta (ty_dsubst1 q0 L0) b (ceval B E D).
Proof.
  destruct (gsem_id_is_equiv j [] [TU j] 0 GK (in_here _ _) HG1 _ _ _ _ genv_src) as (k & T & Gb).
  rewrite tm_dsubst_id_is_equiv, tm_subst_id_is_equiv in Gb; cbn [ty_dsubst tm_dsubst ty_subst tm_subst scons] in Gb.
  destruct (genv_family_lvl [] [] (TU j) A0 (is_equiv_wf _ _ _ _ _ W0 W0 (id_fun_typed _ _ _ W0))) as (k1 & Fam).
  pose proof (Fam _ _ _ _ X cX (genv_nil_at _ _ D HD G) (gcl_point_per _ _ _ _ _ _ _ G H q _ _)) as C0.
  unfold ty_subst1 in C0; rewrite ty_subst_is_equiv in C0; cbn [ty_subst tm_subst scons id_fun] in C0.
  assert (C1 : cteq k1 A0 (ccons cX E) D (is_equiv (TEl (tm_dshift X)) (TEl (tm_dshift X)) id_fun) E (dscons q0 D)).
  { pose proof (proj2 (cteq_ty_dsubst k1 A0 (is_equiv (TEl X) (TEl X) id_fun) dvar dshift (ccons cX E) D E (dscons q0 D) G1 G)
      (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G G1 G (ceenv_refl _) (seq_sym _ _ (dcomp_id_r D)) (ceenv_refl _) (fun n => eq_refl) C0)) as C.
    rewrite ty_dsubst_id, ty_dsubst_is_equiv in C; exact C. }
  pose proof (cteq_line_id j q q a0 U U E E D G G eq_refl Pu (sat_a0 D) dvar) as C2.
  assert (Q : seq (dscons (dsubst (dcomp dvar D) q) (dcomp dvar D)) (dscons q0 D)).
  { rewrite (dsubst_seq _ _ q (dcomp_id_l D)); exact (dscons_seq _ _ _ (dcomp_id_l D)). }
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) G G (ceenv_shift_dvar _ G) Q (ceenv_shift_dvar _ G) Q C2) as C3.
  pose proof cper_id_base_line as Pb.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G1 G C1 (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 G C1) Pid) Gb) as Gm1.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_sym _ _ _ _ _ _ _ G G C3) Pb Gm1) as Gm2.
  exact (gl_lower _ _ _ _ _ _ _ _ _ _ G Pb gty_line_src Gm2).
Qed.

(** The line is valid. *)
Lemma is_equiv_line_valid : kvalid j L (cenv_shift dshift E) (dup D).
Proof.
  apply (kvalid_of_lines _ _ _ _ G); intros xi s sigma x.
  assert (Gr : cereg (cenv_ren xi (cenv_shift s E))) by reg.
  exact (cteq_line_is_equiv j q q a0 U U _ _ (dcomp s D) Gr Gr eq_refl
    (fun sigma0 x0 _ => gcl_per_ren _ _ _ _ _ _ _ G H xi s sigma0 x0 _ _) (sat_a0 _) sigma x).
Qed.

(** The coercion, at one stage. *)
Theorem gl_one_coe_is_equiv p :
  gl_one j L E (dscons (dsubst D p) D) Delta (ty_dsubst1 (dsubst D p) L0)
    (coe_is_equiv u (dsubst D p) q0) (ceval (coe_is_equiv U p q) E D).
Proof.
  exact (GK _ _ _ G is_equiv_line_valid _ _ _ _ _ _ _ _ _ (gcom_prem_coe j L E D Delta L0 q p b B
    (gty_rel_is_equiv_line _ _ _ _ _ _ _ q G H)
    (fun s x => gty_one_is_equiv_line _ _ _ _ _ _ _ q G H s x GK)
    (cteq_line_is_equiv j q q a0 U U E E D G G eq_refl Pu (sat_a0 D))
    (is_equiv_line_wf [] _ _ _ Wl)
    (gl_typed _ _ _ _ _ _ _ _ gl_id_base) gl_id_base gtie_id_base cper_id_base_line)).
Qed.

End Base.

(** The coercion, glued at every later stage. *)
Theorem gl_coe_is_equiv l j U E D Delta u q p : cereg E -> gcode_line l j U E D Delta u ->
  (forall X rho delta, cereg rho -> gkanv j X rho delta) ->
  gl j (is_equiv_line U q) E (dscons (dsubst D p) D) Delta (ty_dsubst1 (dsubst D p) (is_equiv_line u (dsubst D q)))
    (coe_is_equiv u (dsubst D p) (dsubst D q)) (ceval (coe_is_equiv U p q) E D).
Proof.
  intros G H GK s.
  pose proof (proj1 judg_dsubst _ _ (gcl_ctx _ _ _ _ _ _ _ H) s) as HT.
  pose proof (gcode_line_later _ _ _ _ _ _ _ (fun n => n) s (dctx s Delta) G H (ren_ok_id _) HT) as Hl.
  rewrite tm_ren_id in Hl.
  pose proof (cereg_shift s _ G) as Gs.
  pose proof (cereg_ren (fun n => n) _ Gs) as Gi.
  pose proof (gl_one_coe_is_equiv _ _ _ _ _ _ _ q Gi Hl GK p) as Hg.
  rewrite ty_dsubst1_is_equiv_line in Hg |- *.
  rewrite ty_dsubst_is_equiv, tm_dsubst_coe_fun, tm_dsubst_coe_is_equiv; cbn [ty_dsubst]; rewrite !tm_dsubst_dsubst1, !dsubst_comp.
  refine (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ Gi Gs (ceenv_ren_id _) _ (creg_shift _ _ (creg_eval _ _ _ G)) _ Hg).
  - intros [| i]; [unfold dcomp; cbn [dscons]; rewrite dsubst_comp; reflexivity | reflexivity].
  - refine (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _)) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
Qed.

(** The coercion's tie: its term in the environment of the context against the closure's value. *)
Theorem gtie_coe_is_equiv l j U E D Delta u q p : cereg E -> gcode_line l j U E D Delta u ->
  gtie Delta (ty_dsubst1 (dsubst D p) (is_equiv_line u (dsubst D q)))
    (coe_is_equiv u (dsubst D p) (dsubst D q)) (ceval (coe_is_equiv U p q) E D).
Proof.
  intros G H; apply gtie_of_stage; [exact G |]; intros tau xi Theta Hxi HT.
  pose proof (gcode_line_later _ _ _ _ _ _ _ _ _ _ G H Hxi HT) as Hl.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  rewrite ty_dsubst1_is_equiv_line, ty_dsubst_is_equiv, ty_ren_is_equiv, tm_dsubst_coe_fun, tm_ren_coe_fun; cbn [ty_ren ty_dsubst].
  rewrite !tm_point_later, tm_dsubst_coe_is_equiv, tm_ren_coe_is_equiv, !dsubst_comp, tm_dsubst_coe_is_equiv.
  set (u1 := tm_ren xi (tm_dsubst (dup tau) u)) in *.
  change (fun n => dsubst tau (D n)) with (dcomp tau D).
  set (r := dsubst (dcomp tau D) p); set (r' := dsubst (dcomp tau D) q).
  pose proof (cper_coe_is_equiv_line j r r r' r' a0 u1 _ (cenv_id Theta) _ dvar GT Gx eq_refl eq_refl
    (fun s z _ => gcl_tube_id _ _ _ _ _ _ _ Gx HT Hl s z) (sat_a0 dvar)) as Pm.
  pose proof (proj2 (cper_ty_dsubst_seq _ (dscons r dvar) _ dvar (dscons (dsubst dvar r) dvar) _ _ GT ltac:(intros [| n]; reflexivity)) Pm) as P1.
  change (ty_dsubst (dscons r dvar) ?A) with (ty_dsubst1 r A) in P1.
  rewrite ty_dsubst1_is_equiv_line in P1; exact P1.
Qed.

(** * Examples *)

(** Along a trivial direction, the coercion of the identity equivalence is tied to its value. *)
Example gtie_coe_is_equiv_here l j U E D Delta u q : cereg E -> gcode_line l j U E D Delta u ->
  gtie Delta (ty_dsubst1 (dsubst D q) (is_equiv_line u (dsubst D q)))
    (coe_is_equiv u (dsubst D q) (dsubst D q)) (ceval (coe_is_equiv U q q) E D).
Proof. intros G H; exact (gtie_coe_is_equiv _ _ _ _ _ _ _ q q G H). Qed.
