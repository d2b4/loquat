(** A Π line's composition in C4's gluing family, at an argument: the premises of the
    composition in the family at the argument's filler ([gpi_fam_prem]), the composition
    under [com_pi]'s [λ]. Part (n4e4c2a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPi.v (CartesianCircle), whose
    [glued_pi_tube_at], [glued_pi_base_at] and the premises in [glued_com_at_pi] these
    are. Departures: the function's tube is glued at every later stage from the premise
    at each stage ([pf_fun_tube]), an application's computation is related to the
    evaluated application by [cper] rather than read at each fuel ([pf_app_cper]), and
    each has its tie to its computation ([pf_tie], [pf_app_tie]), by the decision of
    2026-11-06 in docs/process/decisions.md.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingKanPiLine GluingKanPiApp.
From Loquat.CartesianUniverses Require Import NbeKanPiBody NbeKanInst ComPiSigmaSteps Presupposition GluingPiParts.
Import ListNotations.

(** * The composition in the family *)

Section Fam.
Variables (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TPi A1 B1) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Variables (L1 L2 : ty) (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
  (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm).
Hypotheses (DA : forall xi s, glu l A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (DB : forall xi s x, cper A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) x x ->
     glu l B1 (ccons x (cenv_ren xi (cenv_shift s Eg))) (dcomp s Dg) (PB xi s x) (EB xi s x))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TPi L1 L2))
  (Hf : gfam A1 Eg Dg PA EA PB (dshift_ctx Delta) L1 L2).

Variables (xi : nat -> nat) (Delta' : list ty) (e : comp) (b0 : tm).

Local Notation y := (dsubst delta r').
Local Notation Ex := (cenv_ren xi (cenv_shift dvar rho)).
Local Notation D0 := (dcomp dvar delta).
Local Notation Ee := (ccons e Ex).
Local Notation AS := (ty_ren S A1).

Hypotheses (Hxi : ren_ok xi Delta Delta') (HD : wf_ctx [] Delta')
  (He : cper A1 Ex (dcomp dvar (dscons y delta)) e e)
  (Gb : gl l A1 Ex (dcomp dvar (dscons y delta)) Delta' (ty_ren xi (ty_dsubst1 y L1)) b0 e)
  (Tb : gtie Delta' (ty_ren xi (ty_dsubst1 y L1)) b0 e).

Local Notation E0 := (cenv_shift dshift Ee).
Local Notation FL := (ty_dsubst (dup dshift) AS).
Local Notation Fv := (fill AS r' cbot abort (var 0)).
Local Notation Fl := (fill (ty_ren xi L1) y cbot abort b0).
Local Notation BF := (ty_subst (scons Fv (fun n => var (S n))) B1).

Hypotheses (KAs : forall s, ckan_at l AS AS (cenv_shift s Ee) (cenv_shift s Ee) (dcomp s D0))
  (TA : gkan_tie AS Ee D0)
  (KF : forall s, ckan_at l FL FL (cenv_shift s E0) (cenv_shift s E0) (dcomp s (dup D0)))
  (GF : forall s, gkan l FL (cenv_shift s E0) (dcomp s (dup D0)))
  (TF : gkan_tie FL E0 (dup D0)).

Local Notation Es s := (cenv_shift s Ee).
Local Notation Dp s x := (dscons x (dcomp s D0)).
Local Notation C := (coe AS r' r (var 0)).

(** The line, tube and base of the composition in the family. *)
Local Notation Tq := (ty_subst1 Fl (ty_ren (up_ren xi) L2)).
Local Notation Fx s x := (ceval Fv (Es s) (Dp s x)).

Let self := gp_self l (TPi A1 B1) rho delta Delta A' r r' a t b T B H.
Let Re := pl_Re A1 rho delta r' xi e He.
Let GE s := pl_GE A1 rho delta r' G xi e He s.
Let GX s := pl_GX rho G xi s.
Let Kf := pl_Kf l A1 rho delta r' G xi e He KF.
Let Fself := pl_fill_self l A1 B1 rho delta Delta A' r r' a t b T B G H xi e He KF.
Let Fam := pl_fam l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB EB DA DB QL Hf xi Delta' e b0
  Hxi HD He Gb Tb KAs KF GF TF.
Let Fg := pl_fill_gl_at l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta' e b0
  Hxi HD He Gb Tb KAs KF GF.
Let Ft := pl_fill_tie_at l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta' e b0
  Hxi HD He Gb Tb KAs KF TF.
Let Cg := pl_coe_tie l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta' e b0
  Hxi HD He Gb Tb KAs TA.

(** ** The family at an argument *)

Lemma pf_fill_per s x : cper A1 (cenv_shift s Ex) (Dp s x) (Fx s x) (Fx s x).
Proof. exact (proj1 (cper_ty_ren _ _ _ _ _ _ (GE s)) (Fself s x)). Qed.

Lemma pf_fam_cteq s x W : cper A1 (cenv_shift s Ex) (Dp s x) W (Fx s x) ->
  cteq l B1 (ccons W (cenv_shift s Ex)) (Dp s x) BF (Es s) (Dp s x).
Proof.
  intros HW; destruct (cper_reg _ _ _ _ _ HW) as (RW & RF).
  assert (GW0 : cereg (ccons W (cenv_shift s Ex))) by (apply cereg_ccons; [exact RW | apply GX]).
  assert (GF0 : cereg (ccons (Fx s x) (cenv_shift s Ex))) by (apply cereg_ccons; [exact RF | apply GX]).
  pose proof (cteq_fam_common _ _ _ _ _ _ _ _ _ _ _ (GX s) (GX s)
    (cteq_pi_line_fam l A1 B1 A1 B1 rho rho delta G G self xi dvar s x) (pf_fill_per s x) HW) as C1.
  pose proof (cteq_pi_inst _ _ _ _ _ G self xi dvar e Fv s x Re (Fself s x)) as C2; cbv zeta in C2.
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ GW0 GF0 (GE s) C1 (cteq_sym _ _ _ _ _ _ _ (GE s) GF0 C2)).
Qed.

Lemma pf_gty s x : gty l BF (Es s) (Dp s x) (dctx s Delta') (ty_dsubst (dscons x s) Tq).
Proof.
  intros tau.
  pose proof (Fam (dcomp tau s) (dsubst tau x)) as Hp.
  assert (Ty : ty_dsubst tau (ty_dsubst (dscons x s) Tq) = ty_dsubst (dscons (dsubst tau x) (dcomp tau s)) Tq).
  { rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; reflexivity. }
  rewrite dctx_comp, Ty.
  refine (gty_one_ext _ _ _ _ _ _ _ _ (GE _) (cereg_shift _ _ (GE s)) (ceenv_sym _ _ (ceenv_shift_comp tau s _ (pl_Ge A1 rho delta r' G xi e He))) _ Hp).
  intros [| i]; [reflexivity | exact (dcomp_assoc tau s D0 i)].
Qed.

(** A function at a point of the line, applied to the filler, in the family at the filler. *)
Lemma pf_gl s x f F W c' : creg F ->
  gl l (TPi A1 B1) (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A') f F ->
  cper A1 (cenv_shift s Ex) (Dp s x) W (Fx s x) ->
  gtie (dctx s Delta') (ty_ren xi (ty_dsubst (dscons x s) L1)) (tm_dsubst (dscons x s) Fl) W ->
  cper BF (Es s) (Dp s x) (capp (cren xi F) W) c' ->
  gl l BF (Es s) (Dp s x) (dctx s Delta') (ty_dsubst (dscons x s) Tq) (app (tm_ren xi f) (tm_dsubst (dscons x s) Fl)) c'.
Proof.
  intros RF Hg HW Tu Hc.
  destruct (cper_reg _ _ _ _ _ HW) as (RW & RX).
  assert (GC0 : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift s rho)))) by (apply cereg_ren, cereg_shift, cereg_shift, G).
  assert (GX0 : cereg (cenv_shift s Ex)) by apply GX.
  pose proof (ceenv_kripke_shift xi dvar s rho G) as Ek.
  assert (Sq : seq (dcomp dvar (dscons x (dcomp s delta))) (Dp s x)) by exact (dcomp_id_dscons_seq x s dvar delta).
  (* The argument, at the closure of the function's domain. *)
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (pl_GC rho G xi s x) GX0 (pl_env rho G xi s x) (pl_seq delta s x) RX (comp_eq_refl _) (Fg s x)) as G1.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GX0 GX0 (pl_line_self l A1 B1 rho delta Delta A' r r' a t b T B G H xi s x) (cper_sym _ _ _ _ _ GX0 HW) G1) as G2.
  rewrite Nat.max_id in G2.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ GX0 GC0 (ceenv_sym _ _ Ek) (seq_sym _ _ Sq) RW (comp_eq_refl _) G2) as G3.
  assert (PW : cper A1 (cenv_ren xi (cenv_shift dvar (cenv_shift s rho))) (dcomp dvar (dscons x (dcomp s delta))) W W).
  { exact (cper_eenv _ _ _ _ _ _ _ GX0 GC0 (ceenv_sym _ _ Ek) (seq_sym _ _ Sq) (cper_refl _ _ _ _ _ GX0 HW)). }
  destruct (gl_fun_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) RF Hg (ren_ok_dsubst s _ _ _ Hxi) (pl_wf Delta' HD s) PW G3 Tu) as (T2 & R).
  (* The instance of the family, as the composition's line. *)
  assert (C2 : cteq l B1 (ccons W (cenv_ren xi (cenv_shift dvar (cenv_shift s rho)))) (dcomp dvar (dscons x (dcomp s delta))) BF (Es s) (Dp s x)).
  { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ RW GX0) (GE s) (cereg_ccons _ _ RW GC0) (GE s) _ (seq_sym _ _ Sq) (ceenv_refl _) (seq_refl _)
      (pf_fam_cteq s x W HW)).
    apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_sym _ _ Ek)]. }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ RW GC0) (GE s) C2 Hc R) as R1.
  rewrite Nat.max_id in R1.
  exact (gl_at_type _ _ _ _ _ _ _ _ _ _ (GE s) (pf_gty s x) R1).
Qed.

Lemma pf_tie s x f F W : creg F -> creg W ->
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') f F ->
  gtie (dctx s Delta') (ty_ren xi (ty_dsubst (dscons x s) L1)) (tm_dsubst (dscons x s) Fl) W ->
  gtie (dctx s Delta') (ty_dsubst (dscons x s) Tq) (app (tm_ren xi f) (tm_dsubst (dscons x s) Fl)) (capp (cren xi F) W).
Proof.
  intros RF RW Tf Tu.
  pose proof (ty_eq_later (dscons x s) xi _ _ _ _ (pl_ren Delta xi Delta' Hxi s x) (pl_wf Delta' HD s) QL) as Q.
  cbn [ty_dsubst ty_ren] in Q.
  destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ Q))) as (_ & W2).
  rewrite ty_dsubst_subst1, ty_dsubst_ren.
  exact (gtie_app _ _ _ _ _ _ _ _ W2 (gl_typed _ _ _ _ _ _ _ _ (Fg s x)) Q (creg_ren _ _ RF) RW
    (gtie_ren xi _ _ _ _ _ RF (ren_ok_dsubst s _ _ _ Hxi) Tf) Tu).
Qed.

(** ** The model's premises *)

Let HF : forall u s x, let E := Es s in let D := Dp s x in
  cper AS E D (ceval u E D) (ceval u E D) ->
  cteq l (ty_subst (scons u (fun n => var (S n))) B1) E D B1 (ccons (ceval u E D) (cenv_shift s Ex)) D :=
  fun u s x => cteq_pi_inst l A1 B1 rho delta G self xi dvar e u s x Re.

Local Notation Tm := (app (tm_ren S T) Fv).
Local Notation Bm := (app (tm_ren S B) C).
Local Notation q := (dsubst delta r).

Theorem pf_model : ckan_prem l BF BF Ee Ee D0 r r r' r' a a Tm Tm Bm Bm.
Proof.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & HL & Hb & Ht & Htb).
  refine (conj eq_refl (conj eq_refl (conj (fun _ => iff_refl _) (conj _ (conj _ (conj _ _)))))).
  - intros s x; exact (pi_line_body l A1 B1 A1 B1 r' r' rho rho delta G G eq_refl self xi dvar e e He Kf HF HF s x).
  - exact (pi_base l A1 B1 A1 B1 r r r' r' B B rho rho delta G G eq_refl eq_refl self Hb xi dvar e e He Kf HF).
  - intros s x Ha; exact (pi_tube l A1 B1 A1 B1 r' r' a T T rho rho delta G G eq_refl self Ht xi dvar e e He Kf HF s x Ha).
  - intros s Ha; exact (pi_adj l A1 B1 A1 B1 r r' r' a T B rho rho delta G G eq_refl self Htb xi dvar e e He Kf HF s Ha).
Qed.

(** ** The tube *)

Lemma pf_kripke u s x : comp_eq (ceval u (cenv_shift s Ex) (Dp s x)) (cren xi (ctube u rho delta s x)).
Proof.
  apply comp_eq_sym; eapply comp_eq_trans;
    [apply comp_eq_ren, comp_eq_sym, comp_eq_shift_dvar, creg_eval, cereg_shift, G |].
  exact (pi_eval_kripke delta xi dvar u rho s x G).
Qed.

Lemma pf_sat s : Semantics.sat (dcomp s D0) a -> Semantics.sat (dcomp s delta) a.
Proof. exact (proj1 (Semantics.sat_ext _ _ a (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_id_l delta)))). Qed.

Lemma pf_fun_tube s x : Semantics.sat (dcomp s delta) a ->
  gl l (TPi A1 B1) (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A')
    (tm_dsubst (dscons x s) t) (ctube T rho delta s x).
Proof.
  intros Ha tau.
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

Lemma pf_tube_gl s x : Semantics.sat (dcomp s D0) a ->
  gl l BF (Es s) (Dp s x) (dctx s Delta') (ty_dsubst (dscons x s) Tq)
    (tm_dsubst (dscons x s) (app (tm_ren xi t) Fl)) (ctube Tm Ee D0 s x).
Proof.
  intros Ha; cbn [tm_dsubst]; rewrite tm_dsubst_ren.
  assert (RF : creg (ctube T rho delta s x)) by (apply creg_eval, cereg_shift, G).
  destruct (cper_reg _ _ _ _ _ (pf_fill_per s x)) as (RX & _).
  refine (pf_gl s x _ _ _ _ RF (pf_fun_tube s x (pf_sat s Ha)) (pf_fill_per s x) (Ft s x) _).
  refine (pf_app_cper _ _ _ T Fv (Es s) (Dp s x) _ _ _ (GE s) (GE s) (creg_ren _ _ RF) RX (pf_kripke T s x) (comp_eq_refl _) _).
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & HL & _ & Ht & _).
  exact (pi_tube l A1 B1 A1 B1 r' r' a T T rho rho delta G G eq_refl self Ht xi dvar e e He Kf HF s x Ha).
Qed.

Lemma pf_tube_tie s x : Semantics.sat (dcomp s D0) a ->
  gtie (dctx s Delta') (ty_dsubst (dscons x s) Tq)
    (tm_dsubst (dscons x s) (app (tm_ren xi t) Fl)) (ctube Tm Ee D0 s x).
Proof.
  intros Ha; cbn [tm_dsubst]; rewrite tm_dsubst_ren.
  assert (RF : creg (ctube T rho delta s x)) by (apply creg_eval, cereg_shift, G).
  destruct (cper_reg _ _ _ _ _ (pf_fill_per s x)) as (RX & _).
  exact (pf_app_tie _ _ _ T Fv (Es s) (Dp s x) _ _ (GE s) (comp_eq_sym _ _ (pf_kripke T s x)) (comp_eq_refl _)
    (pf_tie s x _ _ _ RF RX (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s x (pf_sat s Ha)) (Ft s x))).
Qed.

(** ** The base *)

Lemma pf_fun_base : gl l (TPi A1 B1) (cenv_shift dvar rho) (dscons q (dcomp dvar delta)) (dctx dvar Delta)
  (ty_dsubst (dscons q dvar) A') b (ceval B rho delta).
Proof.
  rewrite dctx_id.
  refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ G (cereg_shift _ _ G) (ceenv_sym _ _ (ceenv_shift_dvar _ G)) _ (creg_eval _ _ _ G)
    (comp_eq_refl _) (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  intros [| i]; [reflexivity | exact (seq_sym _ _ (dcomp_id_l delta) i)].
Qed.

Let Ge := pl_Ge A1 rho delta r' G xi e He.
Let Rc : creg (ceval C Ee D0) := creg_eval _ _ _ Ge.

Lemma pf_base_seq : seq (dscons q D0) (Dp dvar q).
Proof. intros [| i]; [reflexivity | exact (seq_sym _ _ (dcomp_id_l D0) i)]. Qed.

Lemma pf_coe_per : cper A1 (cenv_shift dvar Ex) (Dp dvar q) (ceval C Ee D0) (Fx dvar q).
Proof.
  pose proof (pi_fill_coe l A1 B1 A1 B1 r r' r' rho rho delta G G eq_refl self xi dvar e e He Kf dvar) as L; cbv zeta in L.
  assert (Eq : dsubst (dcomp dvar D0) r = q) by (rewrite dsubst_dcomp, dsubst_id; exact (pl_dim delta r)).
  rewrite Eq in L.
  apply (cper_r_eq _ _ _ _ _ (ceval C Ee D0) (GE dvar) Rc (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ Ge) (dcomp_id_l _))) in L.
  apply (proj1 (cper_ty_ren _ _ _ _ _ _ (GE dvar))) in L.
  exact (cper_sym _ _ _ _ _ (GX dvar) L).
Qed.

Lemma pf_coe_tie : gtie (dctx dvar Delta') (ty_ren xi (ty_dsubst (dscons q dvar) L1)) (tm_dsubst (dscons q dvar) Fl)
  (ceval C Ee D0).
Proof.
  rewrite dctx_id, tm_dsubst1_fill.
  change (ty_dsubst (dscons q dvar) L1) with (ty_dsubst1 q L1); rewrite ty_ren_dsubst1.
  exact Cg.
Qed.

Lemma pf_base_per : cper BF (Es dvar) (Dp dvar q) (capp (cren xi (ceval B rho delta)) (ceval C Ee D0)) (ceval Bm Ee D0).
Proof.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Hb & _ & _).
  pose proof (pi_base l A1 B1 A1 B1 r r r' r' B B rho rho delta G G eq_refl eq_refl self Hb xi dvar e e He Kf HF) as P.
  rewrite (pl_dim delta r) in P.
  apply (pf_app_cper _ _ _ B C Ee D0 (cren xi (ceval B rho delta)) (ceval C Ee D0) _ Ge Ge (creg_ren _ _ (creg_eval _ _ _ G)) Rc
    (comp_eq_sym _ _ (comp_eq_eval_ren B xi rho delta G)) (comp_eq_refl _)) in P.
  exact (cper_eenv _ _ _ _ _ _ _ Ge (GE dvar) (ceenv_sym _ _ (ceenv_shift_dvar _ Ge)) pf_base_seq P).
Qed.

Lemma pf_base_gl : gl l BF Ee (dscons q D0) Delta' (ty_dsubst1 q Tq)
  (app (tm_ren xi b) (coe (ty_ren xi L1) y q b0)) (ceval Bm Ee D0).
Proof.
  pose proof (pf_gl dvar q b _ _ _ (creg_eval _ _ _ G) pf_fun_base pf_coe_per pf_coe_tie pf_base_per) as R.
  rewrite dctx_id, tm_dsubst1_fill in R.
  exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ (GE dvar) Ge (ceenv_shift_dvar _ Ge) (seq_sym _ _ pf_base_seq) (creg_eval _ _ _ Ge) (comp_eq_refl _) R).
Qed.

Lemma pf_base_tie : gtie Delta' (ty_dsubst1 q Tq) (app (tm_ren xi b) (coe (ty_ren xi L1) y q b0)) (ceval Bm Ee D0).
Proof.
  assert (Tf : gtie (dctx dvar Delta) (ty_dsubst (dscons q dvar) A') b (ceval B rho delta))
    by (rewrite dctx_id; exact (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  pose proof (pf_tie dvar q b _ _ (creg_eval _ _ _ G) Rc Tf pf_coe_tie) as R.
  rewrite dctx_id, tm_dsubst1_fill in R.
  exact (pf_app_tie _ _ _ B C Ee D0 _ _ Ge (comp_eq_eval_ren B xi rho delta G) (comp_eq_refl _) R).
Qed.

(** ** The Kan condition *)

Lemma pf_cof : csubst D0 a = csubst delta a.
Proof. unfold dcomp; rewrite <- csubst_comp, csubst_id; reflexivity. Qed.

Lemma pf_kan : kan_ok [] Delta' Tq (dsubst D0 r) (dsubst D0 r') (csubst D0 a) (app (tm_ren xi t) Fl)
  (app (tm_ren xi b) (coe (ty_ren xi L1) y q b0)).
Proof.
  rewrite !(pl_dim delta), pf_cof.
  pose proof (kan_ok_ren xi _ _ _ _ _ _ _ _ _ Hxi HD (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL)) as K.
  cbn [ty_ren] in K.
  assert (Hb0 : has_ty [] Delta' b0 (ty_dsubst1 y (ty_ren xi L1)))
    by (rewrite <- ty_ren_dsubst1; exact (gl_typed _ _ _ _ _ _ _ _ Gb)).
  exact (kan_ok_pi_app _ _ _ _ _ _ _ _ _ b0 HD K Hb0).
Qed.

(** * The premises *)

Theorem gpi_fam_prem : ckan_at l BF BF Ee Ee D0 ->
  gcom_prem l BF Ee D0 Delta' Tq r r' a (app (tm_ren xi t) Fl)
    (app (tm_ren xi b) (coe (ty_ren xi L1) y q b0)) Tm Bm.
Proof.
  intros K.
  refine (gcom_prem_of _ _ _ _ _ _ _ _ _ _ _ _ _ Fam pf_kan _ pf_tube_tie _ _ pf_model K).
  - intros s x Ha; exact (gl_one_of_gl _ _ _ _ _ _ _ _ (GE s) (creg_eval _ _ _ (GE s)) (pf_tube_gl s x Ha)).
  - rewrite (pl_dim delta); exact pf_base_gl.
  - rewrite (pl_dim delta); exact pf_base_tie.
Qed.

End Fam.
