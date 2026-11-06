(** A contraction's parts in C4's gluing family (Gluing.v): the projections, the application and the
    path application of glued terms at the term's own environment and stage ([gl_fst_id],
    [gl_snd_id], [gl_app_id], [gl_papp_id]); and from these, a glued contraction's centre
    ([gl_contr_fst]) and its path to a glued element ([gl_contr_path]), each at the instance by
    [tyof_unique], with the path's tie ([gtie_contr_path]). Part (n4e5c2) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingContrAt.v (CartesianCircle), whose
    [glued_contr_extend_eval] reads these parts from the contraction's type's shape. Departure:
    each part's type is met through its closure.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingContrTy.
From Loquat.CartesianUniverses Require Import GluingKanPiApp Presupposition NbeGlueCodes.
Import ListNotations.

(** * The parts of a glued term, at the stage itself *)

(** What each eliminator gives at [dvar], moved back to the term's own environment and stage. *)

Lemma gl_fst_id l A B E D Delta T u F : cereg E -> creg F ->
  gl l (TSigma A B) E D Delta T u F -> exists T1, gl l A E D Delta T1 (fst u) (cfst F).
Proof.
  intros Gr RF Hf.
  pose proof (cereg_shift dvar _ Gr) as G0.
  pose proof (ceenv_shift_dvar _ Gr) as E0.
  destruct (Hf dvar) as (P & Q & Dg & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ Dg) as (PA & EA & PB & EB & HA & HB & _ & HE).
  apply HE in He; destruct He as (Hb & T1 & T2 & _ & Hg & _).
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G0 (ceenv_sym _ _ E0) (seq_sym _ _ (dcomp_id_l _)) RF (comp_eq_refl _) Hf) as Hf0.
  pose proof (gl_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G0 RF HA HB Hg Hf0) as H1.
  exists T1.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ G0)) as G1.
  refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ G1 Gr _ _ (creg_fst _ RF) (comp_eq_refl _) H1).
  - exact (ceenv_trans _ _ _ (ceenv_ren_id_shift _ G0) E0).
  - exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)).
Qed.

Lemma gl_snd_id l A B E D Delta T u F : cereg E -> creg F ->
  gl l (TSigma A B) E D Delta T u F -> gtie Delta T u F ->
  exists T2, gl l B (ccons (cfst F) E) D Delta T2 (snd u) (csnd F).
Proof.
  intros Gr RF Hf Yf.
  pose proof (cereg_shift dvar _ Gr) as G0.
  pose proof (ceenv_shift_dvar _ Gr) as E0.
  destruct (Hf dvar) as (P & Q & Dg & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ Dg) as (PA & EA & PB & EB & HA & HB & _ & HE).
  apply HE in He; destruct He as (Hb & T1 & T2 & Eq & Hg & _).
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G0 (ceenv_sym _ _ E0) (seq_sym _ _ (dcomp_id_l _)) RF (comp_eq_refl _) Hf) as Hf0.
  pose proof (gl_snd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G0 RF HA HB Hg Hf0 (gtie_fst _ _ _ _ _ _ Eq RF Yf)) as H2.
  exists (ty_subst1 (fst u) T2).
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ G0)) as G1.
  pose proof (creg_fst _ RF) as Rf.
  refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Rf G1) (cereg_ccons _ _ Rf Gr) _ _ (creg_snd _ RF) (comp_eq_refl _) H2).
  - intros [| k]; [apply comp_eq_refl |].
    exact (ceenv_trans _ _ _ (ceenv_ren_id_shift _ G0) E0 k).
  - exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)).
Qed.

Lemma gl_app_id l A1 B1 E D Delta T f F Y u c : cereg E -> creg F -> wf_ctx [] Delta -> cper A1 E D c c ->
  gl l (TPi A1 B1) E D Delta T f F -> gl l A1 E D Delta Y u c -> gtie Delta Y u c ->
  exists T2, gl l B1 (ccons c E) D Delta T2 (app f u) (capp F c).
Proof.
  intros Gr RF Wd Pc Hf Hu Yu.
  pose proof (cereg_shift dvar _ Gr) as Gs.
  pose proof (cereg_ren (fun n => n) _ Gs) as G0.
  pose proof (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)) as E0.
  pose proof (seq_sym _ _ (dcomp_id_l D)) as Q0.
  pose proof (proj1 (cper_reg _ _ _ _ _ Pc)) as Rc.
  destruct (gl_fun_app _ _ _ _ _ _ _ _ _ (fun n => n) Delta Y u c Gr RF Hf (ren_ok_id _) Wd
    (cper_eenv _ _ _ _ _ _ _ Gr G0 E0 Q0 Pc)
    (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G0 E0 Q0 Rc (comp_eq_refl _) Hu) Yu) as (T2 & H).
  rewrite tm_ren_id in H.
  eexists.
  refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Rc G0) (cereg_ccons _ _ Rc Gr) _ (dcomp_id_l _) (creg_app _ _ RF Rc) _ H).
  - intros [| k]; [apply comp_eq_refl |]; exact (ceenv_ren_id_shift _ Gr k).
  - exact (comp_eq_app _ _ _ _ (comp_eq_ren_id _) (comp_eq_refl _)).
Qed.

Lemma gl_papp_id l L a0 a1 E D Delta T u F r : cereg E -> creg F ->
  gl l (TPath L a0 a1) E D Delta T u F -> exists T1, gl l L E (dscons r D) Delta T1 (papp u r) (cpapp F r).
Proof.
  intros Gr RF Hf.
  pose proof (cereg_shift dvar _ Gr) as G0.
  pose proof (ceenv_shift_dvar _ Gr) as E0.
  destruct (Hf dvar) as (P & Q & Dg & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ Dg) as (PA & EA & DA & _ & HE).
  apply HE in He; destruct He as (Hb & T1 & t0 & t1 & _ & Hp & _).
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G0 (ceenv_sym _ _ E0) (seq_sym _ _ (dcomp_id_l _)) RF (comp_eq_refl _) Hf) as Hf0.
  pose proof (gl_papp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar r G0 RF DA Hp Hf0) as H.
  rewrite dctx_id, tm_dsubst_id in H.
  exists (ty_dsubst (dscons r dvar) T1).
  refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_shift dvar _ G0) Gr _ _ (creg_papp _ _ RF) _ H).
  - exact (ceenv_trans _ _ _ (ceenv_shift_dvar _ G0) E0).
  - exact (dscons_seq _ _ _ (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _))).
  - exact (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ RF)).
Qed.

(** * A contraction's parts, at the instance *)

Section Parts.
Variables (l : nat) (Ac : ty) (E : cenv) (D : stage) (Delta : list ty) (A T : ty) (c : tm) (F : comp).
Hypotheses (Gr : cereg E) (RF : creg F) (HA : forall s, cteq l Ac (cenv_shift s E) (dcomp s D) Ac (cenv_shift s E) (dcomp s D))
  (GA : gty l Ac E D Delta A) (Gc : gl l (contractible Ac) E D Delta T c F).

Let HA0 : cteq l Ac E D Ac E D.
Proof.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr) Gr Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _)
    (ceenv_shift_dvar _ Gr) (dcomp_id_l _) (HA dvar)).
Qed.

Theorem gl_contr_fst : gl l Ac E D Delta A (fst c) (cfst F).
Proof.
  destruct (gl_fst_id _ _ _ _ _ _ _ _ _ Gr RF Gc) as (T1 & H).
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr (ceenv_refl _) (seq_refl _) (gl_tyof _ _ _ _ _ _ _ _ Gr H)
    (gty_tyof _ _ _ _ _ _ Gr GA)) as Eq.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr H Eq (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ H))).
Qed.

Variables (x : tm) (Xv : comp) (r : dim).
Hypotheses (Wd : wf_ctx [] Delta) (Yc : gtie Delta T c F) (PF : cper (contractible Ac) E D F F) (PX : cper Ac E D Xv Xv)
  (Gx : gl l Ac E D Delta A x Xv) (Yx : gtie Delta A x Xv).

Theorem gl_contr_path : gl l Ac E D Delta A (papp (app (snd c) x) r) (cpapp (capp (csnd F) Xv) r).
Proof.
  pose proof (proj1 (cper_reg _ _ _ _ _ PX)) as RX.
  pose proof (creg_fst _ RF) as Rf.
  pose proof (cereg_ccons _ _ Rf Gr) as G1.
  pose proof (cereg_ccons _ _ RX G1) as G2.
  assert (HW0 : cteq l Ac E D (ty_ren S Ac) (ccons (cfst F) E) D).
  { apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr G1)); exact HA0. }
  pose proof (proj2 (cper_ty_ren Ac S _ _ _ _ G1) PX) as PX1.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr G1 HW0 PX1 Gx) as Gx1; rewrite Nat.max_id in Gx1.
  destruct (gl_snd_id _ _ _ _ _ _ _ _ _ Gr RF Gc Yc) as (T2 & H1).
  destruct (gl_app_id _ _ _ _ _ _ _ _ _ _ _ _ G1 (creg_snd _ RF) Wd PX1 H1 Gx1 Yx) as (T3 & H2).
  destruct (gl_papp_id _ _ _ _ _ _ _ _ _ _ r G2 (creg_app _ _ (creg_snd _ RF) RX) H2) as (T4 & H3).
  pose proof (proj1 (cper_contr_path _ _ _ _ _ _ _ Gr PF PX) r) as Pp.
  assert (Hm : cteq l (ty_dshift (ty_ren S (ty_ren S Ac))) (ccons Xv (ccons (cfst F) E)) (dscons r D) Ac E D).
  { apply (cteq_sym _ _ _ _ _ _ _ Gr G2); apply (cteq_const_line _ _ _ _ _ _ _ Gr G2).
    apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr G2)); exact HW0. }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G2 Gr Hm Pp H3) as H4; rewrite Nat.max_id in H4.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr (ceenv_refl _) (seq_refl _) (gl_tyof _ _ _ _ _ _ _ _ Gr H4)
    (gty_tyof _ _ _ _ _ _ Gr GA)) as Eq.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr H4 Eq (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ H4))).
Qed.
End Parts.

(** * Its tie *)

Lemma contr_family_inst g A : ty_subst1 g (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))) =
  TPi A (TPath (ty_dshift (ty_ren S A)) (tm_ren S g) (var 0)).
Proof.
  unfold ty_subst1; cbn.
  rewrite ty_subst_ren, ty_subst_dshift, !ty_subst_ren, ty_subst_id, <- (ty_subst_id (ty_ren S A)), ty_subst_ren.
  reflexivity.
Qed.

Lemma gtie_contr_path Delta A c F x Xv r : wf_ty [] Delta A -> has_ty [] Delta c (contractible A) -> has_ty [] Delta x A ->
  creg F -> creg Xv -> gtie Delta (contractible A) c F -> gtie Delta A x Xv ->
  gtie Delta A (papp (app (snd c) x) r) (cpapp (capp (csnd F) Xv) r).
Proof.
  intros WA Hc Hx RF RX Yc Yx.
  pose proof (contractible_wf _ _ _ WA) as WC.
  destruct (wf_sigma_inv _ _ _ _ WC) as (_ & WP).
  pose proof (T_fst _ _ _ _ _ Hc) as Tf.
  pose proof (gtie_snd _ _ _ _ _ _ WP Tf (TE_refl _ _ _ WC) RF Yc) as Y1.
  rewrite contr_family_inst in Y1.
  pose proof (T_snd _ _ _ _ _ Hc) as Ts.
  rewrite contr_family_inst in Ts.
  pose proof (has_ty_wf_ty _ _ _ _ Ts) as WF1.
  destruct (wf_pi_inv _ _ _ _ WF1) as (_ & WQ).
  pose proof (gtie_app _ _ _ _ _ _ _ _ WQ Hx (TE_refl _ _ _ WF1) (creg_snd _ RF) RX Y1 Yx) as Y2.
  rewrite path_inst in Y2.
  pose proof (T_app _ _ _ _ _ _ Ts Hx) as Ta.
  rewrite path_inst in Ta.
  pose proof (has_ty_wf_ty _ _ _ _ Ta) as WP2.
  pose proof (gtie_papp _ _ _ _ _ _ _ r (TE_refl _ _ _ WP2) (creg_app _ _ (creg_snd _ RF) RX) Y2) as Y3.
  rewrite ty_dsubst1_shift in Y3; exact Y3.
Qed.

(** * Examples *)

(** The centre of a contraction at the booleans. *)
Example gl_contr_fst_bool l E D Delta A T c F : cereg E -> creg F -> gty l TBool E D Delta A ->
  gl l (contractible TBool) E D Delta T c F -> gl l TBool E D Delta A (fst c) (cfst F).
Proof. intros Gr RF GA Gc; exact (gl_contr_fst _ _ _ _ _ _ _ _ _ Gr RF GA Gc). Qed.
