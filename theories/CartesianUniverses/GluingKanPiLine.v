(** A Π line in C4's gluing family: the parts of its generic instance
    ([gpi_line_parts]), glued at every point of the line under every renaming, and
    for an argument glued at the line's target, the premises of its coercion
    ([pl_coe_prem]), the coercion ([pl_coe_gl], [pl_coe_tie]), the filler at each
    point ([pl_fill_gl_at], [pl_fill_tie_at]) and the family at the filler
    ([pl_fam]), the line of the composition under [com_pi]'s [λ]. Part (n4e4c1) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPi.v (CartesianCircle), whose
    [glued_pi_fam_at] and the coercion and filler in [glued_com_at_pi] these are.
    Departures: C3 reads a line's parts from its shape; here they are the generic
    instance's, by the clause at Π, which holds them at every later stage. An
    argument also has its tie to its computation ([gkan_tie], GluingKanStage.v), by
    the decision of 2026-11-06 in docs/process/decisions.md.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingKanStage.
From Loquat.CartesianUniverses Require Import NbeSemComplete NbeElPrem NbeKanGlueEl NbeKanInst Presupposition NbeKanExt
  NbeNeApp.
Import ListNotations.

(** * The generic instance's parts *)

Section Line.
Variables (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TPi A1 B1) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Theorem gpi_line_parts : exists L1 L2 PA EA PB EB,
  (forall xi s, glu l A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s)) /\
  (forall xi s x, cper A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) x x ->
     glu l B1 (ccons x (cenv_ren xi (cenv_shift s Eg))) (dcomp s Dg) (PB xi s x) (EB xi s x)) /\
  ty_eq [] (dshift_ctx Delta) A' (TPi L1 L2) /\ gfam A1 Eg Dg PA EA PB (dshift_ctx Delta) L1 L2.
Proof.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P & E & D & Hp).
  rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
  destruct (glu_pi_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & SP & _).
  destruct (proj1 (SP _ _) Hp) as (_ & L1 & L2 & Q & Hf).
  exists L1, L2, PA, EA, PB, EB; split; [exact DA | split; [exact DB | split; [exact Q | exact Hf]]].
Qed.

Lemma pl_self sigma x : cteq l (TPi A1 B1) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
  (TPi A1 B1) (cenv_shift sigma rho) (dscons x (dcomp sigma delta)).
Proof. exact (proj1 (proj2 (proj2 (proj2 (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H)))) sigma x). Qed.

Section Body.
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

Lemma pl_Re : creg e.
Proof. exact (proj1 (cper_reg _ _ _ _ _ He)). Qed.

Lemma pl_GX s : cereg (cenv_shift s Ex).
Proof. apply cereg_shift, cereg_ren, cereg_shift, G. Qed.

Lemma pl_GE s : cereg (cenv_shift s Ee).
Proof. apply cereg_shift, cereg_ccons; [exact pl_Re | apply cereg_ren, cereg_shift, G]. Qed.

Lemma pl_ren s x : ren_ok xi (dctx (dscons x s) (dshift_ctx Delta)) (dctx s Delta').
Proof. rewrite dctx_dscons_dshift; exact (ren_ok_dsubst _ _ _ _ Hxi). Qed.

Lemma pl_wf s : wf_ctx [] (dctx s Delta').
Proof. exact (proj1 judg_dsubst _ _ HD s). Qed.

Lemma pl_env s x : ceenv (cenv_ren xi (cenv_shift (dscons x s) Eg)) (cenv_shift s Ex).
Proof.
  refine (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) _)) (ceenv_ren_shift xi s dvar rho G)).
  intros k; apply comp_eq_refl.
Qed.

Lemma pl_seq s x : seq (dcomp (dscons x s) Dg) (dscons x (dcomp s D0)).
Proof.
  intros [| i]; [reflexivity |]; unfold dcomp; cbn [dscons]; unfold dshift_dim.
  rewrite dsubst_comp, dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

Lemma pl_line_self s x : cteq l A1 (cenv_shift s Ex) (dscons x (dcomp s D0)) A1 (cenv_shift s Ex) (dscons x (dcomp s D0)).
Proof. exact (cteq_pi_line_dom l A1 B1 A1 B1 rho rho delta G G pl_self xi dvar s x). Qed.

Lemma pl_line_ren s x : cteq l A1 (cenv_shift s Ex) (dscons x (dcomp s D0)) AS (cenv_shift s Ee) (dscons x (dcomp s D0)).
Proof. exact (proj2 (cteq_ty_ren_r _ _ _ _ _ S _ _ (pl_GX s) (pl_GE s)) (pl_line_self s x)). Qed.

(** The domain at a point of the line, as [ty_ren S A1] reads it. *)
Lemma pl_dom s x : gty_one l AS (cenv_shift s Ee) (dscons x (dcomp s D0)) (dctx s Delta') (ty_dsubst (dscons x s) (ty_ren xi L1)).
Proof.
  pose proof (proj1 (proj2 Hf _ xi _ (pl_ren s x) (pl_wf s))) as Hp.
  rewrite ty_dsubst_ren.
  refine (gty_one_model _ _ _ _ _ _ _ _ _ (pl_GX s) (pl_GE s) (pl_line_ren s x)
    (gty_one_ext _ _ _ _ _ _ _ _ _ (pl_GX s) (pl_env s x) (pl_seq s x) (ex_intro _ _ (ex_intro _ _ (conj (DA xi _) Hp))))).
  apply cereg_ren, cereg_shift, cereg_shift, G.
Qed.

Lemma pl_dim q : dsubst D0 q = dsubst delta q.
Proof. rewrite dsubst_dcomp, dsubst_id; reflexivity. Qed.

Lemma pl_G0 : cereg Ex.
Proof. apply cereg_ren, cereg_shift, G. Qed.

Lemma pl_Ge : cereg Ee.
Proof. apply cereg_ccons; [exact pl_Re | exact pl_G0]. Qed.

(** The target's stage, as the line's point at the identity reads it. *)
Lemma pl_tseq : seq (dscons y (dcomp dvar D0)) (dcomp dvar (dscons y delta)).
Proof.
  intros [| i]; unfold dcomp; cbn [dscons]; rewrite ?dsubst_id; reflexivity.
Qed.

(** The argument, at the line's source for its coercion. *)
Lemma pl_arg_cper : cper AS Ee (dscons y D0) e (ceval (var 0) Ee D0).
Proof.
  apply (proj2 (cper_ty_ren _ _ _ _ _ _ pl_Ge)).
  refine (cper_r_ccof _ _ _ _ _ _ pl_G0 (creg_eval _ _ _ pl_Ge) (ccof_sym _ _ (ccof_var 0 _ D0 pl_Ge)) _).
  refine (cper_eenv _ _ _ _ _ _ _ pl_G0 pl_G0 (ceenv_refl _) _ He).
  intros [| i]; unfold dcomp; cbn [dscons]; rewrite ?dsubst_id; reflexivity.
Qed.

Lemma pl_line_cteq : cteq l A1 Ex (dcomp dvar (dscons y delta)) AS Ee (dscons y D0).
Proof.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (pl_GX dvar) (pl_GE dvar) pl_G0 pl_Ge (ceenv_shift_dvar _ pl_G0) pl_tseq
    (ceenv_shift_dvar _ pl_Ge) (dscons_seq _ _ _ (dcomp_id_l _)) (pl_line_ren dvar y)).
Qed.

Lemma pl_wf_L1 : wf_ty [] (dshift_ctx Delta') (ty_ren xi L1).
Proof.
  destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ QL))) as (W & _).
  exact (wf_ty_ren _ _ _ _ _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD) W).
Qed.

Theorem pl_coe_prem : ckan_at l AS AS Ee Ee D0 ->
  gcom_prem l AS Ee D0 Delta' (ty_ren xi L1) r' r cbot abort b0 abort (var 0).
Proof.
  intros K.
  pose proof pl_arg_cper as Pe.
  assert (Hs : forall s x, cteq l AS (cenv_shift s Ee) (dscons x (dcomp s D0)) AS (cenv_shift s Ee) (dscons x (dcomp s D0))).
  { intros s x; refine (cteq_refl _ _ _ _ _ _ _ (pl_GE s) (pl_GX s) (cteq_sym _ _ _ _ _ _ _ (pl_GX s) (pl_GE s) (pl_line_ren s x))). }
  refine (gcom_prem_coe l AS Ee D0 Delta' (ty_ren xi L1) r' r b0 (var 0) pl_dom Hs pl_wf_L1 _ _ _ _ K); rewrite pl_dim.
  - rewrite <- ty_ren_dsubst1; exact (gl_typed _ _ _ _ _ _ _ _ Gb).
  - rewrite <- ty_ren_dsubst1.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ pl_G0 pl_Ge pl_line_cteq Pe Gb) as Hg.
    rewrite Nat.max_id in Hg; exact Hg.
  - rewrite <- ty_ren_dsubst1.
    exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ pl_Ge) (ccof_sym _ _ (ccof_var 0 _ D0 pl_Ge)) Tb).
  - exact (cper_refl _ _ _ _ _ pl_Ge (cper_sym _ _ _ _ _ pl_Ge Pe)).
Qed.

(** * The argument's coercion and filler *)

Local Notation E0 := (cenv_shift dshift Ee).
Local Notation FL := (ty_dsubst (dup dshift) AS).
Local Notation Fv := (fill AS r' cbot abort (var 0)).
Local Notation Fl := (fill (ty_ren xi L1) y cbot abort b0).
Local Notation BF := (ty_subst (scons Fv (fun n => var (S n))) B1).

(** The Kan predicates of the domain and of the filler's line. *)
Hypotheses (GA : forall s, gkan l AS (cenv_shift s Ee) (dcomp s D0))
  (KAs : forall s, ckan_at l AS AS (cenv_shift s Ee) (cenv_shift s Ee) (dcomp s D0))
  (TA : gkan_tie AS Ee D0)
  (KF : forall s, ckan_at l FL FL (cenv_shift s E0) (cenv_shift s E0) (dcomp s (dup D0)))
  (GF : forall s, gkan l FL (cenv_shift s E0) (dcomp s (dup D0)))
  (TF : gkan_tie FL E0 (dup D0)).

Lemma pl_KA : ckan_at l AS AS Ee Ee D0.
Proof.
  exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (pl_GE dvar) (pl_GE dvar) pl_Ge pl_Ge
    (ceenv_shift_dvar _ pl_Ge) (ceenv_shift_dvar _ pl_Ge) (dcomp_id_l _) (KAs dvar)).
Qed.

Lemma pl_GE0 : cereg E0.
Proof. apply cereg_shift, pl_Ge. Qed.

Lemma pl_K0 : ckan_at l FL FL E0 E0 (dup D0).
Proof.
  exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ pl_GE0) (cereg_shift _ _ pl_GE0) pl_GE0 pl_GE0
    (ceenv_shift_dvar _ pl_GE0) (ceenv_shift_dvar _ pl_GE0) (dcomp_id_l _) (KF dvar)).
Qed.

(** The domain's instances, related to the closure [ty_ren S A1] reads. *)
Lemma pl_rel : gty_rel (dshift_ctx Delta') (ty_ren xi L1) AS E0 (dup D0).
Proof.
  pose proof (gty_rel_ren xi _ _ _ _ _ _ (cereg_shift _ _ G) (ren_ok_dshift _ _ _ Hxi) (proj1 Hf)) as Hr.
  intros tau xi2 Theta H2 HT.
  destruct (Hr tau xi2 Theta H2 HT) as (k & C); exists k.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  assert (Gr : cereg (cenv_ren xi2 (cenv_shift tau E0))) by (apply cereg_ren, cereg_shift, pl_GE0).
  apply (proj2 (cteq_ty_ren_r _ _ _ _ _ S _ _ GT Gr)).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GT _ GT _ (ceenv_refl _) (seq_refl _) _ _ C).
  - apply cereg_ren, cereg_shift, cereg_ren, cereg_shift, G.
  - exact (cereg_ren xi2 _ (cereg_shift tau _ (cereg_shift dshift _ pl_G0))).
  - apply ceenv_ren, ceenv_shift.
    refine (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_seq _ _ _ G _)) (ceenv_ren_shift xi dshift dvar rho G)).
    intros i; reflexivity.
  - apply dcomp_seq; [apply seq_refl |].
    intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; unfold dshift_dim.
    rewrite dsubst_id; reflexivity.
Qed.

Theorem pl_coe_gl : gl l AS Ee (dscons (dsubst delta r) D0) Delta' (ty_dsubst1 (dsubst delta r) (ty_ren xi L1))
  (coe (ty_ren xi L1) y (dsubst delta r) b0) (ceval (coe AS r' r (var 0)) Ee D0).
Proof.
  pose proof (gcoe_gl _ _ _ _ _ _ _ _ _ _ pl_Ge GA KAs (pl_coe_prem pl_KA)) as Hg.
  rewrite !pl_dim in Hg; exact Hg.
Qed.

Theorem pl_coe_tie : gtie Delta' (ty_dsubst1 (dsubst delta r) (ty_ren xi L1))
  (coe (ty_ren xi L1) y (dsubst delta r) b0) (ceval (coe AS r' r (var 0)) Ee D0).
Proof.
  pose proof (gcoe_tie _ _ _ _ _ _ _ _ _ _ TA (pl_coe_prem pl_KA) pl_rel) as Hg.
  rewrite !pl_dim in Hg; exact Hg.
Qed.

Theorem pl_fill_gl : gl l FL E0 (dscons (dvar 0) (dup D0)) (dshift_ctx Delta') (ty_ren xi L1) Fl (ceval Fv E0 (dup D0)).
Proof.
  pose proof (gfill_gl _ _ _ _ _ _ _ _ _ _ _ _ _ pl_Ge (pl_coe_prem pl_KA) pl_K0 GF KF) as Hg.
  rewrite pl_dim in Hg; exact Hg.
Qed.

Theorem pl_fill_tie : gtie (dshift_ctx Delta') (ty_ren xi L1) Fl (ceval Fv E0 (dup D0)).
Proof.
  pose proof (gfill_tie _ _ _ _ _ _ _ _ _ _ _ _ _ pl_Ge (pl_coe_prem pl_KA) pl_K0 TF pl_rel) as Hg.
  rewrite pl_dim in Hg; exact Hg.
Qed.

(** * The filler at a point of the line *)

Local Notation Es s := (cenv_shift s Ee).
Local Notation Dp s x := (dscons x (dcomp s D0)).
Local Notation Cl s x := (cenv_ren xi (cenv_shift (dscons x s) Eg)).

Lemma pl_GC s x : cereg (Cl s x).
Proof. apply cereg_ren, cereg_shift, cereg_shift, G. Qed.

Lemma pl_Kf s y0 : ckan_at l FL FL (Es s) (Es s) (Dp s y0).
Proof.
  assert (Gs : cereg (cenv_shift (dscons y0 s) E0)) by (apply cereg_shift, pl_GE0).
  pose proof (proj1 (gen_point D0 Ee s y0 pl_Ge)) as Eg0.
  exact (ckan_at_ext _ _ _ _ _ _ _ _ _ Gs Gs (pl_GE _) (pl_GE _) Eg0 Eg0 (dcomp_dup_r_seq _ _) (KF (dscons y0 s))).
Qed.

Lemma pl_fill_self s x : cper AS (Es s) (Dp s x) (ceval Fv (Es s) (Dp s x)) (ceval Fv (Es s) (Dp s x)).
Proof. exact (proj1 (fill_coe_kan l A1 B1 A1 B1 rho rho delta G G pl_self r' r' xi dvar e e eq_refl He pl_Kf s x)). Qed.

(** The filler's value, at the point, is its value at the generic point shifted. *)
Lemma pl_fill_eq s x : comp_eq (comp_shift (dscons x s) (ceval Fv E0 (dup D0))) (ceval Fv (Es s) (Dp s x)).
Proof.
  refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ pl_GE0) (comp_eq_eval _ _ _ _ _ _ (dcomp_dup_r_seq _ _))).
  exact (proj1 (gen_point D0 Ee s x pl_Ge)).
Qed.

(** The closure that the domain's clause names at the point, as [ty_ren S A1]'s. *)
Lemma pl_line_cl s x : cteq l AS (Es s) (Dp s x) A1 (Cl s x) (dcomp (dscons x s) Dg).
Proof.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (pl_GE s) (pl_GX s) (pl_GE s) (pl_GC s x) (ceenv_refl _) (seq_refl _)
    (ceenv_sym _ _ (pl_env s x)) (seq_sym _ _ (pl_seq s x))
    (cteq_sym _ _ _ _ _ _ _ (pl_GX s) (pl_GE s) (pl_line_ren s x))).
Qed.

(** The filler's line at the point, as the domain's closure. *)
Lemma pl_fl_cl s x : cteq l FL (cenv_shift (dscons x s) E0) (dcomp (dscons x s) (dscons (dvar 0) (dup D0)))
  A1 (Cl s x) (dcomp (dscons x s) Dg).
Proof.
  assert (Gs : cereg (cenv_shift (dscons x s) E0)) by (apply cereg_shift, pl_GE0).
  pose proof (fill_cteq l AS Ee D0 Delta' (ty_ren xi L1) r' r cbot abort b0 abort (var 0) pl_Ge (pl_coe_prem pl_KA) (dscons x s) x) as C.
  assert (GL : cereg (cenv_shift (dcomp (dscons x s) dshift) Ee)) by (apply cereg_shift, pl_Ge).
  refine (cteq_trans _ _ _ _ _ _ _ _ _ _ Gs (pl_GE s) (pl_GC s x) _ (pl_line_cl s x)).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs GL Gs (pl_GE s) (ceenv_refl _) _ (ceenv_shift_seq _ _ _ pl_Ge _) _
    (cteq_sym _ _ _ _ _ _ _ GL Gs C)).
  - intros [| i]; reflexivity.
  - intros i; reflexivity.
  - intros [| i]; reflexivity.
Qed.

(** The filler, at the point, glued in the domain's clause. *)
Theorem pl_fill_gl_at s x : gl l A1 (Cl s x) (dcomp (dscons x s) Dg) (dctx s Delta')
  (ty_ren xi (ty_dsubst (dscons x s) L1)) (tm_dsubst (dscons x s) Fl) (ceval Fv (Es s) (Dp s x)).
Proof.
  pose proof (gl_dsubst l (dscons x s) _ _ _ _ _ _ _ pl_GE0 (creg_eval _ _ _ pl_GE0) pl_fill_gl) as Gm.
  rewrite dctx_dscons_dshift, (ty_dsubst_ren L1) in Gm.
  assert (Gs : cereg (cenv_shift (dscons x s) E0)) by (apply cereg_shift, pl_GE0).
  assert (Pc : cper A1 (Cl s x) (dcomp (dscons x s) Dg) (comp_shift (dscons x s) (ceval Fv E0 (dup D0)))
      (ceval Fv (Es s) (Dp s x))).
  { pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ (pl_GE s)) (pl_fill_self s x)) as P.
    apply (cper_eenv _ _ _ _ _ _ _ (pl_GX s) (pl_GC s x) (ceenv_sym _ _ (pl_env s x)) (seq_sym _ _ (pl_seq s x))) in P.
    exact (cper_l_eq _ _ _ _ _ _ (pl_GC s x) (creg_shift _ _ (creg_eval _ _ _ pl_GE0)) (comp_eq_sym _ _ (pl_fill_eq s x)) P). }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gs (pl_GC s x) (pl_fl_cl s x) Pc Gm) as Hg.
  rewrite Nat.max_id in Hg; exact Hg.
Qed.

Theorem pl_fill_tie_at s x : gtie (dctx s Delta') (ty_ren xi (ty_dsubst (dscons x s) L1)) (tm_dsubst (dscons x s) Fl)
  (ceval Fv (Es s) (Dp s x)).
Proof.
  pose proof (gtie_dsubst (dscons x s) _ _ _ _ (creg_eval _ _ _ pl_GE0) pl_fill_tie) as Ht.
  rewrite dctx_dscons_dshift, ty_dsubst_ren in Ht.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (pl_GE s)) (pl_fill_eq s x) Ht).
Qed.

Lemma pl_fill_per s x : cper A1 (Cl s x) (dcomp (dscons x s) Dg) (ceval Fv (Es s) (Dp s x)) (ceval Fv (Es s) (Dp s x)).
Proof.
  pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ (pl_GE s)) (pl_fill_self s x)) as P.
  exact (cper_eenv _ _ _ _ _ _ _ (pl_GX s) (pl_GC s x) (ceenv_sym _ _ (pl_env s x)) (seq_sym _ _ (pl_seq s x)) P).
Qed.

(** The family at the filler, as the line of the composition under [com_pi]'s [λ]. *)
Theorem pl_fam s x : gty_one l BF (Es s) (Dp s x) (dctx s Delta')
  (ty_dsubst (dscons x s) (ty_subst1 Fl (ty_ren (up_ren xi) L2))).
Proof.
  pose proof (pl_fill_per s x) as Px.
  pose proof (proj2 (proj2 Hf _ xi _ (pl_ren s x) (pl_wf s)) _ _ Px
    (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) DA (pl_fill_gl_at s x)) (pl_fill_tie_at s x)) as Hp.
  rewrite ty_dsubst_subst1, ty_dsubst_ren.
  (* The family's closure, against the instance's. *)
  assert (Ge1 : cereg (ccons (ceval Fv (Es s) (Dp s x)) (Cl s x))) by (apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Px)) | exact (pl_GC s x)]).
  assert (Ge2 : cereg (ccons (ceval Fv (Es s) (Dp s x)) (cenv_shift s Ex))) by (apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Px)) | exact (pl_GX s)]).
  pose proof (cteq_pi_inst _ _ _ _ _ G pl_self xi dvar e Fv s x pl_Re (pl_fill_self s x)) as C; cbv zeta in C.
  assert (C2 : cteq l B1 (ccons (ceval Fv (Es s) (Dp s x)) (Cl s x)) (dcomp (dscons x s) Dg) BF (Es s) (Dp s x)).
  { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Ge2 (pl_GE s) Ge1 (pl_GE s) _ (seq_sym _ _ (pl_seq s x)) (ceenv_refl _) (seq_refl _)
      (cteq_sym _ _ _ _ _ _ _ (pl_GE s) Ge2 C)).
    apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_sym _ _ (pl_env s x))]. }
  refine (gty_one_model _ _ _ _ _ _ _ _ _ Ge1 (pl_GE s) C2 (ex_intro _ _ (ex_intro _ _ (conj (DB xi _ _ Px) Hp)))).
Qed.

End Body.
End Line.

(** * Examples *)

(** A line of functions on booleans has parts at its generic instance. *)
Example gpi_line_parts_bool l rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l (TPi TBool TBool) rho delta Delta A' r r' a t b T B ->
  exists L1 L2, ty_eq [] (dshift_ctx Delta) A' (TPi L1 L2).
Proof.
  intros G H; destruct (gpi_line_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (L1 & L2 & _ & _ & _ & _ & _ & _ & Q & _).
  exists L1, L2; exact Q.
Qed.
