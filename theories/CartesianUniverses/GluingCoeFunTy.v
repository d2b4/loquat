(** The type of [coe_fun] (ComU.v) along a line of codes (GluingCodeLine.v) in C4's gluing family: the
    function type between the decodings of the line's ends is related to the closure's
    ([gty_rel_fun_el]) and glued ([gcf_ty]). Part (n4e6c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following GluingEquivPoint.v's [gfun_point], whose parts come from an
    equivalence and these from the line, and C4's NbeEquivContr.v's [cteq_fun_reached]. C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingCodeLine.
From Loquat.CartesianUniverses Require Import GluingPathConst NbeKanCoeFun GluingTeq NbeSemComplete Presupposition NbeSimClo NbeKanLeftSubst.
Import ListNotations.

(** A tie read in the environment of a later context, against the closure moved to that stage. *)
Lemma gtie_stage Gamma A c (Z : tm) E D tau xi Theta : cereg E -> ren_ok xi (dctx tau Gamma) Theta -> wf_ctx [] Theta ->
  gtie Gamma A c (ceval Z E D) ->
  cper (ty_ren xi (ty_dsubst tau A)) (cenv_id Theta) dvar (ceval (tm_ren xi (tm_dsubst tau c)) (cenv_id Theta) dvar)
    (ceval (tm_dsubst (dcomp tau D) Z) (cenv_ren xi (cenv_shift tau E)) dvar).
Proof.
  intros G Hxi HT Hc.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  pose proof (cper_r_eq _ _ _ _ _ _ GT (creg_eval Z _ _ Gx) (comp_eq_later Z xi tau E D G) (Hc tau xi Theta Hxi HT)) as P.
  refine (cper_r_sim _ _ _ _ _ _ GT (creg_eval _ _ _ Gx) (fun m => eval_dsubst_sim m Z _ _ _) _).
  exact (cper_r_eq _ _ _ _ _ _ GT (creg_eval _ _ _ Gx) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (dcomp_id_l _))) P).
Qed.

(** Conversely, a tie from its reading in the environment of each later context. *)
Lemma gtie_of_stage Gamma A c (Z : tm) E D : cereg E ->
  (forall tau xi Theta, ren_ok xi (dctx tau Gamma) Theta -> wf_ctx [] Theta ->
    cper (ty_ren xi (ty_dsubst tau A)) (cenv_id Theta) dvar (ceval (tm_ren xi (tm_dsubst tau c)) (cenv_id Theta) dvar)
      (ceval (tm_dsubst (dcomp tau D) Z) (cenv_ren xi (cenv_shift tau E)) dvar)) ->
  gtie Gamma A c (ceval Z E D).
Proof.
  intros G K tau xi Theta Hxi HT.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  refine (cper_r_eq _ _ _ _ _ _ GT (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))) (comp_eq_sym _ _ (comp_eq_later _ _ _ _ _ G)) _).
  pose proof (cper_csim_r _ _ _ _ _ _ _ GT (creg_eval _ _ _ GT) (creg_eval _ _ _ Gx) (csim_refl _) (csim_dsubst_at (dcomp tau D) Z (cenv_ren xi (cenv_shift tau E)) dvar) (K tau xi Theta Hxi HT)) as P1.
  exact (cper_r_eq _ _ _ _ _ _ GT (creg_eval _ _ _ Gx) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (dcomp_id_l _)) P1).
Qed.

(** A type equal to a closure moved to the identity stage is equal to the closure at its own. *)
Lemma cteq_stage j T Theta A Ex Dx : cereg Ex ->
  cteq j T (cenv_id Theta) dvar (ty_dsubst Dx A) Ex dvar -> cteq j T (cenv_id Theta) dvar A Ex Dx.
Proof.
  intros Gx C.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GT Gx GT Gx (ceenv_refl _) (dcomp_id_l dvar) (ceenv_refl _) (dcomp_id_l Dx)
    (proj1 (cteq_ty_dsubst _ _ _ dvar Dx _ _ _ _ GT Gx) _)).
  rewrite ty_dsubst_id; exact C.
Qed.

(** A function type between decodings is related to its closure, given its codes' ties. *)
Lemma gty_rel_fun_el j X Y E D Gamma a b : cereg E ->
  gtie Gamma (TU j) a (ceval X E D) -> gtie Gamma (TU j) b (ceval Y E D) ->
  gty_rel Gamma (TPi (TEl a) (ty_ren S (TEl b))) (TPi (TEl X) (ty_ren S (TEl Y))) E D.
Proof.
  intros G Ha Hb tau xi Theta Hxi HT; exists j; rewrite ty_fun_later.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  apply cteq_stage; [exact Gx |]; cbn [ty_dsubst]; rewrite ty_dsubst_ren.
  pose proof (gtie_stage _ _ _ _ _ _ _ _ _ G Hxi HT Ha) as Pa; pose proof (gtie_stage _ _ _ _ _ _ _ _ _ G Hxi HT Hb) as Pb.
  apply cteq_fun_reached; [exact GT | exact Gx | |]; apply kreach_cteq_el; first [exact GT | exact Gx | exact Pa | exact Pb].
Qed.

Section FunTy.
Variables (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm) (q p : dim).
Hypotheses (G : cereg E) (H : gcode_line l j U E D Delta u).

Local Notation q0 := (dsubst D q).
Local Notation p0 := (dsubst D p).
Local Notation X := (tm_dsubst1 q U).
Local Notation Y := (tm_dsubst1 p U).
Local Notation T1 := (TEl (tm_dsubst1 q0 u)).
Local Notation T2 := (ty_ren S (TEl (tm_dsubst1 p0 u))).

Let HD : wf_ctx [] Delta := gcl_ctx _ _ _ _ _ _ _ H.
Let Wl : wf_ty [] (dshift_ctx Delta) (TEl u) := gcl_wf_line _ _ _ _ _ _ _ H.
Let Tf : has_ty [] Delta (coe_fun u q0 p0) (TPi T1 T2) := coe_fun_typed [] Delta u q0 p0 Wl.
Let Gx xi sigma : cereg (cenv_ren xi (cenv_shift sigma E)) := cereg_ren xi _ (cereg_shift sigma _ G).

Lemma gcf_self : cteq j (TPi (TEl X) (ty_ren S (TEl Y))) E D (TPi (TEl X) (ty_ren S (TEl Y))) E D.
Proof.
  apply cteq_fun_reached; [exact G | exact G | |]; apply kreach_cteq_el; try assumption;
    apply (gcl_point_per _ _ _ _ _ _ _ G H).
Qed.

(** A part of the function type, at a later stage and renaming. *)
Lemma gcf_part r sigma xi Theta : ren_ok xi (dctx sigma Delta) Theta -> wf_ctx [] Theta ->
  gty_one j (TEl (tm_dsubst1 r U)) (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) Theta
    (ty_ren xi (ty_dsubst sigma (TEl (tm_dsubst1 (dsubst D r) u)))).
Proof.
  intros Hxi HT; cbn [ty_ren ty_dsubst]; rewrite tm_point_later, dsubst_comp.
  exact (gcl_point_el _ _ _ _ _ _ _ (Gx xi sigma) (gcode_line_later _ _ _ _ _ _ _ _ _ _ G H Hxi HT) r).
Qed.

Lemma gcf_fam sigma xi Theta b x : ren_ok xi (dctx sigma Delta) Theta -> wf_ctx [] Theta ->
  cper (TEl X) (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) x x ->
  gty_one j (ty_ren S (TEl Y)) (ccons x (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D) Theta
    (ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma T2))).
Proof.
  intros Hxi HT Hx.
  pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (Gx xi sigma)) as Gc.
  rewrite ty_dsubst_ren, ty_ren_up_shift, ty_subst1_shift.
  assert (Sf : cteq j (TEl Y) (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) (TEl Y) (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)).
  { apply teq_decode_urel; [exact (Gx xi sigma) | exact (Gx xi sigma) |].
    exact (proj1 (cper_univ_iff j E D _ _) (gcl_point_per _ _ _ _ _ _ _ (Gx xi sigma) (gcode_line_later _ _ _ _ _ _ _ _ _ _ G H Hxi HT) p E D)). }
  exact (gty_one_model _ _ _ _ _ _ _ _ _ (Gx xi sigma) Gc (proj2 (cteq_ty_ren_r _ (TEl Y) _ _ (TEl Y) S _ _ (Gx xi sigma) Gc) Sf) (gcf_part p sigma xi Theta Hxi HT)).
Qed.

(** The function type, glued. *)
Lemma gcf_ty : gty_one j (TPi (TEl X) (ty_ren S (TEl Y))) E D Delta (TPi T1 T2).
Proof.
  destruct gcf_self as (R & T0); destruct (glu_of_teq _ _ _ _ _ _ _ _ T0 G G) as (P & Q & Dg).
  exists P, Q; split; [exact Dg |].
  pose proof (gcl_point_tie _ _ _ _ _ _ _ G H q) as Yq; pose proof (gcl_point_tie _ _ _ _ _ _ _ G H p) as Yp.
  pose proof (has_ty_wf_ty _ _ _ _ Tf) as WF.
  destruct (wf_pi_inv _ _ _ _ WF) as (_ & WB).
  refine (gpi_of _ _ _ _ _ _ _ _ _ _ G WF (wf_ty_wf_ctx _ _ _ WB) (gty_rel_fun_el _ _ _ _ _ _ _ _ G Yq Yp) (gty_rel_el _ _ _ _ _ _ G Yq) _ _ Dg).
  - exact (fun sigma xi Theta Hxi HT => gcf_part q sigma xi Theta Hxi HT).
  - intros sigma xi Theta Hxi HT b x Hx _ _; exact (gcf_fam sigma xi Theta b x Hxi HT Hx).
Qed.

End FunTy.

(** * Examples *)

(** The function type from a point of the line to itself. *)
Example gcf_ty_here l j U E D Delta u q : cereg E -> gcode_line l j U E D Delta u ->
  gty_one j (TPi (TEl (tm_dsubst1 q U)) (ty_ren S (TEl (tm_dsubst1 q U)))) E D Delta
    (TPi (TEl (tm_dsubst1 (dsubst D q) u)) (ty_ren S (TEl (tm_dsubst1 (dsubst D q) u)))).
Proof. intros G H; exact (gcf_ty _ _ _ _ _ _ _ q q G H). Qed.
