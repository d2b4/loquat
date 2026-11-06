(** An equivalence and a point in C4's gluing family (Gluing.v): given an equivalence glued and tied to
    its closure's, and a point glued and tied ([gequiv_point]), the function type and the fiber over the
    point are glued as types ([gty_fun_point], [gty_fiber_point]), with the model's equalities and
    relations that a composition in the fiber reads. Part (n4e5c4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingContrAt.v (CartesianCircle), [glued_ty_hfiber], and
    GluingFiberAt.v. Departure: C3 reads each type from its shape; here it is read through the relation
    to its closure, whose parts at renamed environments come from the equivalence's Π part
    ([cteq_fun_at]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingFiberTy GluingContrParts.
From Loquat.CartesianUniverses Require Import GluingTeq GluingTieGlue Presupposition NbeSemComplete.
Import ListNotations.

(** * What the section reads *)

(** An equivalence glued and tied to its closure, and a point glued and tied to its closure. *)
Record gequiv_point (l : nat) (T B : ty) (f v : tm) (Tc Bc : ty) (Fc Vc : tm) (E0 : cenv) (D0 : stage) (Gamma : list ty) : Prop := {
  gep_eq : cteq l (equiv Tc Bc) E0 D0 (equiv Tc Bc) E0 D0;
  gep_per : cper (equiv Tc Bc) E0 D0 (ceval Fc E0 D0) (ceval Fc E0 D0);
  gep_T : gty l Tc E0 D0 Gamma T;
  gep_B : gty l Bc E0 D0 Gamma B;
  gep_f : gl l (equiv Tc Bc) E0 D0 Gamma (equiv T B) f (ceval Fc E0 D0);
  gep_tie : gequiv_tie Tc Fc Bc E0 D0 Gamma (equiv T B) f;
  gep_v : gl l Bc E0 D0 Gamma B v (ceval Vc E0 D0);
  gep_v_tie : gtie Gamma B v (ceval Vc E0 D0);
  gep_v_per : cper Bc E0 D0 (ceval Vc E0 D0) (ceval Vc E0 D0)
}.

Lemma gep_stage l T B f v Tc Bc Fc Vc E0 D0 Gamma s : cereg E0 ->
  gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma ->
  gequiv_point l (ty_dsubst s T) (ty_dsubst s B) (tm_dsubst s f) (tm_dsubst s v) Tc Bc Fc Vc (cenv_shift s E0) (dcomp s D0) (dctx s Gamma).
Proof.
  intros G H.
  pose proof (cereg_shift s _ G) as Gs.
  assert (Ev : forall t, comp_eq (comp_shift s (ceval t E0 D0)) (ceval t (cenv_shift s E0) (dcomp s D0)))
    by (intros t; exact (comp_eq_shift_eval _ _ _ _ G)).
  assert (Pv : forall X t, cper X E0 D0 (ceval t E0 D0) (ceval t E0 D0) ->
    cper X (cenv_shift s E0) (dcomp s D0) (ceval t (cenv_shift s E0) (dcomp s D0)) (ceval t (cenv_shift s E0) (dcomp s D0))).
  { intros X t P; exact (cper_ext _ _ _ _ _ _ _ Gs (Ev t) (Ev t) (creg_eval _ _ _ Gs) (creg_eval _ _ _ Gs) (cper_shift _ _ _ _ _ s G P)). }
  assert (Gv : forall X Y t u, gl l X E0 D0 Gamma Y u (ceval t E0 D0) ->
    gl l X (cenv_shift s E0) (dcomp s D0) (dctx s Gamma) (ty_dsubst s Y) (tm_dsubst s u) (ceval t (cenv_shift s E0) (dcomp s D0))).
  { intros X Y t u Hg; exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gs Gs (ceenv_refl _) (seq_refl _) (creg_eval _ _ _ Gs) (Ev t)
      (gl_dsubst _ s _ _ _ _ _ _ _ G (creg_eval _ _ _ G) Hg)). }
  assert (Yv : forall Y t u, gtie Gamma Y u (ceval t E0 D0) ->
    gtie (dctx s Gamma) (ty_dsubst s Y) (tm_dsubst s u) (ceval t (cenv_shift s E0) (dcomp s D0))).
  { intros Y t u Hy; exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ Gs) (Ev t) (gtie_dsubst s _ _ _ _ (creg_eval _ _ _ G) Hy)). }
  destruct H as [He Pe GT GB Gf [Rf Yf] Gw Yw Pw]; constructor.
  - exact (cteq_shift _ _ _ _ _ _ _ s G G He).
  - exact (Pv _ _ Pe).
  - exact (gty_dsubst _ s _ _ _ _ _ G GT).
  - exact (gty_dsubst _ s _ _ _ _ _ G GB).
  - rewrite <- ty_dsubst_equiv; exact (Gv _ _ _ _ Gf).
  - rewrite <- ty_dsubst_equiv; split; [exact (gty_rel_dsubst _ _ _ _ _ _ G Rf) | exact (Yv _ _ _ Yf)].
  - exact (Gv _ _ _ _ Gw).
  - exact (Yv _ _ _ Yw).
  - exact (Pv _ _ Pw).
Qed.

(** * The parts at every environment reached *)

Lemma cteq_of_form l X E D : cereg E ->
  (forall xi s, cteq l X (cenv_ren xi (cenv_shift s E)) (dcomp s D) X (cenv_ren xi (cenv_shift s E)) (dcomp s D)) ->
  forall E1 E1' D1, kreach E E D E1 E1' D1 -> cteq l X E1 D1 X E1' D1.
Proof.
  intros G H E1 E1' D1 K.
  destruct (kreach_reg _ _ _ _ _ _ G G K) as (G1 & G1').
  destruct (kreach_form _ _ _ _ _ _ G G K) as (xi & s & H1 & H2 & H3).
  pose proof (cereg_ren xi _ (cereg_shift s _ G)) as Gx.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gx Gx G1 G1' (ceenv_sym _ _ H1) (seq_sym _ _ H3) (ceenv_sym _ _ H2) (seq_sym _ _ H3) (H xi s)).
Qed.

Section Point.
Variables (l : nat) (T B : ty) (f v : tm) (Tc Bc : ty) (Fc Vc : tm) (E0 : cenv) (D0 : stage) (Gamma : list ty).
Local Notation Ex xi s := (cenv_ren xi (cenv_shift s E0)).
Hypotheses (Gr : cereg E0) (H : gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma).

Let RF : creg (ceval Fc E0 D0) := creg_eval _ _ _ Gr.
Let RV : creg (ceval Vc E0 D0) := creg_eval _ _ _ Gr.
Let Te : has_ty [] Gamma f (equiv T B) := gl_typed _ _ _ _ _ _ _ _ (gep_f _ _ _ _ _ _ _ _ _ _ _ _ H).
Let Tv : has_ty [] Gamma v B := gl_typed _ _ _ _ _ _ _ _ (gep_v _ _ _ _ _ _ _ _ _ _ _ _ H).
Let Wd : wf_ctx [] Gamma := has_ty_wf_ctx _ _ _ _ Te.
Let WF : wf_ty [] Gamma (TPi T (ty_ren S B)) := has_ty_wf_ty _ _ _ _ (T_fst _ _ _ _ _ Te).

Let HF : cteq l (TPi Tc (ty_ren S Bc)) E0 D0 (TPi Tc (ty_ren S Bc)) E0 D0 :=
  proj1 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ Gr Gr (gep_eq _ _ _ _ _ _ _ _ _ _ _ _ H)).
Let HT xi s : cteq l Tc (Ex xi s) (dcomp s D0) Tc (Ex xi s) (dcomp s D0) := proj1 (cteq_fun_at _ _ _ _ _ _ _ _ _ Gr Gr HF xi s).
Let HB xi s : cteq l Bc (Ex xi s) (dcomp s D0) Bc (Ex xi s) (dcomp s D0) := proj2 (cteq_fun_at _ _ _ _ _ _ _ _ _ Gr Gr HF xi s).
Theorem gep_reach_T E1 E1' D1 : kreach E0 E0 D0 E1 E1' D1 -> cteq l Tc E1 D1 Tc E1' D1.
Proof. exact (cteq_of_form _ _ _ _ Gr HT E1 E1' D1). Qed.

Theorem gep_reach_B E1 E1' D1 : kreach E0 E0 D0 E1 E1' D1 -> cteq l Bc E1 D1 Bc E1' D1.
Proof. exact (cteq_of_form _ _ _ _ Gr HB E1 E1' D1). Qed.


(** The function's relation, read off the equivalence's. *)
Let Yfun : gfun_tie Tc Fc Bc E0 D0 Gamma (TPi T (ty_ren S B)) (fst f) :=
  gequiv_tie_fun _ _ _ _ _ _ _ _ _ Gr (has_ty_wf_ty _ _ _ _ Te) (gep_tie _ _ _ _ _ _ _ _ _ _ _ _ H).

Let RelT : gty_rel Gamma T Tc E0 D0.
Proof.
  intros tau xi Delta Hxi HD; destruct (proj1 Yfun tau xi Delta Hxi HD) as (k & C); exists k.
  rewrite ty_fun_later in C.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as Gx.
  pose proof (proj1 (cteq_fun_at _ _ _ _ _ _ _ _ _ GE Gx C (fun n => n) dvar)) as C1.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ GE)) (cereg_ren _ _ (cereg_shift _ _ Gx)) GE Gx
    (ceenv_ren_id_shift _ GE) (dcomp_id_l _) (ceenv_ren_id_shift _ Gx) (dcomp_id_l _) C1).
Qed.

(** * The function type *)

Theorem gfun_point : exists P Q, glu l (TPi Tc (ty_ren S Bc)) E0 D0 P Q /\ P Gamma (TPi T (ty_ren S B)).
Proof.
  destruct HF as (R & D).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P & Q & Dg).
  exists P, Q; split; [exact Dg |].
  destruct (wf_pi_inv _ _ _ _ WF) as (_ & WB).
  refine (gpi_of _ _ _ _ _ _ _ _ _ _ Gr WF (wf_ty_wf_ctx _ _ _ WB) (proj1 Yfun) RelT _ _ Dg).
  - intros sigma xi Delta Hxi HD; exact (gty_at _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (gty_later _ _ _ _ _ _ _ _ _ Gr Hxi HD (gep_T _ _ _ _ _ _ _ _ _ _ _ _ H))).
  - intros sigma xi Delta Hxi HD b x Hx _ _.
    rewrite ty_dsubst_ren, ty_ren_up_shift, ty_subst1_shift.
    pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
    pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) Gx) as Gc.
    assert (C : cteq l Bc (Ex xi sigma) (dcomp sigma D0) (ty_ren S Bc) (ccons x (Ex xi sigma)) (dcomp sigma D0))
      by (apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gx Gc)); exact (HB xi sigma)).
    exact (gty_one_model _ _ _ _ _ _ _ _ _ Gx Gc C
      (gty_at _ _ _ _ _ _ Gx (gty_later _ _ _ _ _ _ _ _ _ Gr Hxi HD (gep_B _ _ _ _ _ _ _ _ _ _ _ _ H)))).
Qed.

(** The function itself. *)
Theorem gep_fun_per : cper (TPi Tc (ty_ren S Bc)) E0 D0 (ceval (fst Fc) E0 D0) (ceval (fst Fc) E0 D0).
Proof.
  pose proof (gep_per _ _ _ _ _ _ _ _ _ _ _ _ H) as P.
  pose proof (cper_sigma_fst _ _ _ _ _ _ _ _ Gr (creg_fst _ RF) (creg_fst _ RF) (ccof_refl _) (ccof_refl _) P) as Pf.
  exact (cper_l_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (ccof_sym _ _ (ccof_eval_fst _ _ _ Gr))
    (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (ccof_sym _ _ (ccof_eval_fst _ _ _ Gr)) Pf)).
Qed.

Let RFun : forall E1 E1' D1, kreach E0 E0 D0 E1 E1' D1 ->
  cteq l (TPi Tc (ty_ren S Bc)) E1 D1 (TPi Tc (ty_ren S Bc)) E1' D1.
Proof.
  intros E1 E1' D1 K; destruct (kreach_reg _ _ _ _ _ _ Gr Gr K) as (G1 & G1').
  apply (cteq_fun_reached _ _ _ _ _ _ _ _ G1 G1'); intros E2 E2' D2 K2;
    [apply gep_reach_T | apply gep_reach_B]; exact (kreach_trans _ _ _ _ _ _ _ _ _ K K2).
Qed.

Let glf : gl l (TPi Tc (ty_ren S Bc)) E0 D0 Gamma (TPi T (ty_ren S B)) (equiv_fun f) (ceval (equiv_fun Fc) E0 D0).
Proof.
  destruct gfun_point as (P & Q & D & Hp).
  destruct (gl_fst_id _ _ _ _ _ _ _ _ _ Gr RF (gep_f _ _ _ _ _ _ _ _ _ _ _ _ H)) as (T1 & H1).
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr (creg_fst _ RF) (ccof_eval_fst _ _ _ Gr) gep_fun_per) as Pm.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr HF Pm H1) as H2; rewrite Nat.max_id in H2.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr (ceenv_refl _) (seq_refl _) (gl_tyof _ _ _ _ _ _ _ _ Gr H2)
    (glu_tyof _ _ _ _ _ _ _ D Gr _ _ Hp)) as Eq.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr H2 Eq (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ H2))).
Qed.

Let Yf : gtie Gamma (TPi T (ty_ren S B)) (equiv_fun f) (ceval (equiv_fun Fc) E0 D0) :=
  gtie_ccof _ _ _ _ _ (creg_eval _ _ _ Gr) (ccof_sym _ _ (ccof_eval_fst _ _ _ Gr)) (proj2 Yfun).

(** * The fiber *)

Let PFx xi s : cper (TPi Tc (ty_ren S Bc)) (Ex xi s) (dcomp s D0) (ceval (equiv_fun Fc) (Ex xi s) (dcomp s D0)) (ceval (equiv_fun Fc) (Ex xi s) (dcomp s D0)) :=
  kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ Gr Gr RFun gep_fun_per (kreach_ren1 _ _ _ _ _).
Let PVx xi s : cper Bc (Ex xi s) (dcomp s D0) (ceval Vc (Ex xi s) (dcomp s D0)) (ceval Vc (Ex xi s) (dcomp s D0)) :=
  kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ Gr Gr gep_reach_B (gep_v_per _ _ _ _ _ _ _ _ _ _ _ _ H) (kreach_ren1 _ _ _ _ _).

Let Wfib : wf_ty [] Gamma (contractible (hfiber T B (equiv_fun f) v)) :=
  has_ty_wf_ty _ _ _ _ (has_ty_equiv_contr _ _ _ _ _ _ Te Tv).

Theorem cteq_fiber_point E1 E1' D1 : kreach E0 E0 D0 E1 E1' D1 ->
  cteq l (hfiber Tc Bc (equiv_fun Fc) Vc) E1 D1 (hfiber Tc Bc (equiv_fun Fc) Vc) E1' D1.
Proof.
  intros K; destruct (kreach_reg _ _ _ _ _ _ Gr Gr K) as (G1 & G1').
  apply (cteq_hfiber_reached _ _ _ _ _ _ _ _ _ _ _ _ G1 G1').
  - intros E2 E2' D2 K2; exact (gep_reach_T _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ K K2)).
  - intros E2 E2' D2 K2; exact (gep_reach_B _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ K K2)).
  - exact (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ Gr Gr RFun gep_fun_per K).
  - exact (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ Gr Gr gep_reach_B (gep_v_per _ _ _ _ _ _ _ _ _ _ _ _ H) K).
Qed.

Let fib_eq : cteq l (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 :=
  cteq_fiber_point _ _ _ (kreach_refl _ _ _).

Theorem gty_rel_fiber_point : gty_rel Gamma (hfiber T B (equiv_fun f) v) (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 /\
  gty_rel Gamma (contractible (hfiber T B (equiv_fun f) v)) (contractible (hfiber Tc Bc (equiv_fun Fc) Vc)) E0 D0.
Proof. exact (gty_rel_fiber _ _ _ _ _ _ _ _ _ _ _ Gr (proj1 Yfun) Yf (gep_v_tie _ _ _ _ _ _ _ _ _ _ _ _ H)). Qed.

Theorem gfiber_point : exists P Q, glu l (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 P Q /\ P Gamma (hfiber T B (equiv_fun f) v).
Proof.
  destruct fib_eq as (R & D).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P & Q & Dg).
  exists P, Q; split; [exact Dg |].
  destruct (wf_sigma_inv _ _ _ _ Wfib) as (WX & _).
  exact (gfiber_of _ _ _ _ _ _ _ _ _ _ _ _ Gr WX (gep_T _ _ _ _ _ _ _ _ _ _ _ _ H) (gep_B _ _ _ _ _ _ _ _ _ _ _ _ H) HB (proj1 Yfun)
    glf Yf PFx (gep_v _ _ _ _ _ _ _ _ _ _ _ _ H) (gep_v_tie _ _ _ _ _ _ _ _ _ _ _ _ H) PVx _ _ Dg).
Qed.

End Point.

(** * At every stage *)

Theorem gty_fun_point l T B f v Tc Bc Fc Vc E0 D0 Gamma : cereg E0 -> gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma ->
  gty l (TPi Tc (ty_ren S Bc)) E0 D0 Gamma (TPi T (ty_ren S B)).
Proof.
  intros G H sigma.
  destruct (gfun_point _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) (gep_stage _ _ _ _ _ _ _ _ _ _ _ _ sigma G H)) as (P & Q & D & Hp).
  exists P, Q; split; [exact D | rewrite ty_dsubst_fun; exact Hp].
Qed.

Theorem gty_fiber_point l T B f v Tc Bc Fc Vc E0 D0 Gamma : cereg E0 -> gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma ->
  gty l (hfiber Tc Bc (equiv_fun Fc) Vc) E0 D0 Gamma (hfiber T B (equiv_fun f) v).
Proof.
  intros G H sigma.
  destruct (gfiber_point _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) (gep_stage _ _ _ _ _ _ _ _ _ _ _ _ sigma G H)) as (P & Q & D & Hp).
  exists P, Q; split; [exact D | rewrite ty_dsubst_hfiber; exact Hp].
Qed.

(** * Examples *)

(** At the booleans, the function type of an equivalence is glued as a type. *)
Example gty_fun_point_bool l T B f v Fc Vc E0 D0 Gamma : cereg E0 ->
  gequiv_point l T B f v TBool TBool Fc Vc E0 D0 Gamma ->
  gty l (TPi TBool (ty_ren S TBool)) E0 D0 Gamma (TPi T (ty_ren S B)).
Proof. exact (fun G H => gty_fun_point _ _ _ _ _ _ _ _ _ _ _ _ G H). Qed.
