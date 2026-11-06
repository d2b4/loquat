(** A Π line's composition in C4's gluing family, at an argument: the family at the
    argument's filler at each point of the line ([pf_gty]), a function's application
    in it ([pf_gl], [pf_tie]), and the composition's premises in the completeness
    model ([pf_model]). Part (n4e4c2a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPi.v (CartesianCircle), whose
    [glued_pi_tube_at] and the premises in [glued_com_at_pi] these read. Departures:
    each application has its tie to its computation ([pf_tie]), by the decision of
    2026-11-06 in docs/process/decisions.md.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingKanPiPoint GluingKanPiApp.
From Loquat.CartesianUniverses Require Import NbeKanPiBody NbeKanInst Presupposition.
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

Lemma pf_inst u s x : let E := Es s in let D := Dp s x in
  cper AS E D (ceval u E D) (ceval u E D) ->
  cteq l (ty_subst (scons u (fun n => var (S n))) B1) E D B1 (ccons (ceval u E D) (cenv_shift s Ex)) D.
Proof. exact (cteq_pi_inst l A1 B1 rho delta G self xi dvar e u s x Re). Qed.

Local Notation Tm := (app (tm_ren S T) Fv).
Local Notation Bm := (app (tm_ren S B) C).
Local Notation q := (dsubst delta r).

Theorem pf_model : ckan_prem l BF BF Ee Ee D0 r r r' r' a a Tm Tm Bm Bm.
Proof.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & HL & Hb & Ht & Htb).
  refine (conj eq_refl (conj eq_refl (conj (fun _ => iff_refl _) (conj _ (conj _ (conj _ _)))))).
  - intros s x; exact (pi_line_body l A1 B1 A1 B1 r' r' rho rho delta G G eq_refl self xi dvar e e He Kf pf_inst pf_inst s x).
  - exact (pi_base l A1 B1 A1 B1 r r r' r' B B rho rho delta G G eq_refl eq_refl self Hb xi dvar e e He Kf pf_inst).
  - intros s x Ha; exact (pi_tube l A1 B1 A1 B1 r' r' a T T rho rho delta G G eq_refl self Ht xi dvar e e He Kf pf_inst s x Ha).
  - intros s Ha; exact (pi_adj l A1 B1 A1 B1 r r' r' a T B rho rho delta G G eq_refl self Htb xi dvar e e He Kf pf_inst s Ha).
Qed.

End Fam.
