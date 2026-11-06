(** A Π line in C4's gluing family, at each point of the line: for an argument glued at
    the line's target, its filler ([pl_fill_gl_at], [pl_fill_tie_at]) and the family at
    the filler ([pl_fam]), the line of the composition under [com_pi]'s [λ]. Part
    (n4e4c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPi.v (CartesianCircle), whose
    [glued_pi_fam_at] and the filler in [glued_com_at_pi] these are. Departures: as in
    GluingKanPiLine.v, the line's parts are the generic instance's, and an argument
    has its tie to its computation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingKanPiLine.
From Loquat.CartesianUniverses Require Import NbeElPrem NbeKanGlueEl NbeKanInst NbeKanExt
 .
Import ListNotations.

Section Point.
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

(** The Kan predicates of the domain and of the filler's line. *)
Hypotheses (KAs : forall s, ckan_at l AS AS (cenv_shift s Ee) (cenv_shift s Ee) (dcomp s D0))
  (KF : forall s, ckan_at l FL FL (cenv_shift s E0) (cenv_shift s E0) (dcomp s (dup D0)))
  (GF : forall s, gkan l FL (cenv_shift s E0) (dcomp s (dup D0)))
  (TF : gkan_tie FL E0 (dup D0)).

Let Re := pl_Re A1 rho delta r' xi e He.
Let GX s := pl_GX rho G xi s.
Let GE s := pl_GE A1 rho delta r' G xi e He s.
Let Rn s x := pl_ren Delta xi Delta' Hxi s x.
Let Wf s := pl_wf Delta' HD s.
Let Env s x := line_env rho G xi s x.
Let Sq s x := line_seq delta s x.
Let LR s x := pl_line_ren l A1 B1 rho delta Delta A' r r' a t b T B G H xi e He s x.
Let Ge := pl_Ge A1 rho delta r' G xi e He.
Let CP := pl_coe_prem l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta' e b0 Hxi HD He Gb Tb.
Let KA := pl_KA l A1 rho delta r' G xi e He KAs.
Let GE0 := pl_GE0 A1 rho delta r' G xi e He.
Let FG := pl_fill_gl l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta' e b0 Hxi HD He Gb Tb KAs KF GF.
Let FT := pl_fill_tie l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta' e b0 Hxi HD He Gb Tb KAs KF TF.

(** * The filler at a point of the line *)

Local Notation Es s := (cenv_shift s Ee).
Local Notation Dp s x := (dscons x (dcomp s D0)).
Local Notation Cl s x := (cenv_ren xi (cenv_shift (dscons x s) Eg)).

Lemma pl_GC s x : cereg (Cl s x).
Proof. apply cereg_ren, cereg_shift, cereg_shift, G. Qed.

Lemma pl_Kf s y0 : ckan_at l FL FL (Es s) (Es s) (Dp s y0).
Proof.
  assert (Gs : cereg (cenv_shift (dscons y0 s) E0)) by (apply cereg_shift, GE0).
  pose proof (proj1 (gen_point D0 Ee s y0 Ge)) as Eg0.
  exact (ckan_at_ext _ _ _ _ _ _ _ _ _ Gs Gs (GE _) (GE _) Eg0 Eg0 (dcomp_dup_r_seq _ _) (KF (dscons y0 s))).
Qed.

Lemma pl_fill_self s x : cper AS (Es s) (Dp s x) (ceval Fv (Es s) (Dp s x)) (ceval Fv (Es s) (Dp s x)).
Proof. exact (proj1 (fill_coe_kan l A1 B1 A1 B1 rho rho delta G G (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H) r' r' xi dvar e e eq_refl He pl_Kf s x)). Qed.

(** The filler's value, at the point, is its value at the generic point shifted. *)
Lemma pl_fill_eq s x : comp_eq (comp_shift (dscons x s) (ceval Fv E0 (dup D0))) (ceval Fv (Es s) (Dp s x)).
Proof.
  refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE0) (comp_eq_eval _ _ _ _ _ _ (dcomp_dup_r_seq _ _))).
  exact (proj1 (gen_point D0 Ee s x Ge)).
Qed.

(** The closure that the domain's clause names at the point, as [ty_ren S A1]'s. *)
Lemma pl_line_cl s x : cteq l AS (Es s) (Dp s x) A1 (Cl s x) (dcomp (dscons x s) Dg).
Proof.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GE s) (GX s) (GE s) (pl_GC s x) (ceenv_refl _) (seq_refl _)
    (ceenv_sym _ _ (Env s x)) (seq_sym _ _ (Sq s x))
    (cteq_sym _ _ _ _ _ _ _ (GX s) (GE s) (LR s x))).
Qed.

(** The filler's line at the point, as the domain's closure. *)
Lemma pl_fl_cl s x : cteq l FL (cenv_shift (dscons x s) E0) (dcomp (dscons x s) (dscons (dvar 0) (dup D0)))
  A1 (Cl s x) (dcomp (dscons x s) Dg).
Proof.
  assert (Gs : cereg (cenv_shift (dscons x s) E0)) by (apply cereg_shift, GE0).
  pose proof (fill_cteq l AS Ee D0 Delta' (ty_ren xi L1) r' r cbot abort b0 abort (var 0) Ge (CP KA) (dscons x s) x) as C.
  assert (GL : cereg (cenv_shift (dcomp (dscons x s) dshift) Ee)) by (apply cereg_shift, Ge).
  refine (cteq_trans _ _ _ _ _ _ _ _ _ _ Gs (GE s) (pl_GC s x) _ (pl_line_cl s x)).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs GL Gs (GE s) (ceenv_refl _) _ (ceenv_shift_seq _ _ _ Ge _) _
    (cteq_sym _ _ _ _ _ _ _ GL Gs C)).
  - intros [| i]; reflexivity.
  - intros i; reflexivity.
  - intros [| i]; reflexivity.
Qed.

(** The filler, at the point, glued in the domain's clause. *)
Theorem pl_fill_gl_at s x : gl l A1 (Cl s x) (dcomp (dscons x s) Dg) (dctx s Delta')
  (ty_ren xi (ty_dsubst (dscons x s) L1)) (tm_dsubst (dscons x s) Fl) (ceval Fv (Es s) (Dp s x)).
Proof.
  pose proof (gl_dsubst l (dscons x s) _ _ _ _ _ _ _ GE0 (creg_eval _ _ _ GE0) FG) as Gm.
  rewrite dctx_dscons_dshift, (ty_dsubst_ren L1) in Gm.
  assert (Gs : cereg (cenv_shift (dscons x s) E0)) by (apply cereg_shift, GE0).
  assert (Pc : cper A1 (Cl s x) (dcomp (dscons x s) Dg) (comp_shift (dscons x s) (ceval Fv E0 (dup D0)))
      (ceval Fv (Es s) (Dp s x))).
  { pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ (GE s)) (pl_fill_self s x)) as P.
    apply (cper_eenv _ _ _ _ _ _ _ (GX s) (pl_GC s x) (ceenv_sym _ _ (Env s x)) (seq_sym _ _ (Sq s x))) in P.
    exact (cper_l_eq _ _ _ _ _ _ (pl_GC s x) (creg_shift _ _ (creg_eval _ _ _ GE0)) (comp_eq_sym _ _ (pl_fill_eq s x)) P). }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gs (pl_GC s x) (pl_fl_cl s x) Pc Gm) as Hg.
  rewrite Nat.max_id in Hg; exact Hg.
Qed.

Theorem pl_fill_tie_at s x : gtie (dctx s Delta') (ty_ren xi (ty_dsubst (dscons x s) L1)) (tm_dsubst (dscons x s) Fl)
  (ceval Fv (Es s) (Dp s x)).
Proof.
  pose proof (gtie_dsubst (dscons x s) _ _ _ _ (creg_eval _ _ _ GE0) FT) as Ht.
  rewrite dctx_dscons_dshift, ty_dsubst_ren in Ht.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (GE s)) (pl_fill_eq s x) Ht).
Qed.

Lemma pl_fill_per s x : cper A1 (Cl s x) (dcomp (dscons x s) Dg) (ceval Fv (Es s) (Dp s x)) (ceval Fv (Es s) (Dp s x)).
Proof.
  pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ (GE s)) (pl_fill_self s x)) as P.
  exact (cper_eenv _ _ _ _ _ _ _ (GX s) (pl_GC s x) (ceenv_sym _ _ (Env s x)) (seq_sym _ _ (Sq s x)) P).
Qed.

(** The family at the filler, as the line of the composition under [com_pi]'s [λ]. *)
Theorem pl_fam s x : gty_one l BF (Es s) (Dp s x) (dctx s Delta')
  (ty_dsubst (dscons x s) (ty_subst1 Fl (ty_ren (up_ren xi) L2))).
Proof.
  pose proof (pl_fill_per s x) as Px.
  pose proof (proj2 (proj2 Hf _ xi _ (Rn s x) (Wf s)) _ _ Px
    (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) DA (pl_fill_gl_at s x)) (pl_fill_tie_at s x)) as Hp.
  rewrite ty_dsubst_subst1, ty_dsubst_ren.
  (* The family's closure, against the instance's. *)
  assert (Ge1 : cereg (ccons (ceval Fv (Es s) (Dp s x)) (Cl s x))) by (apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Px)) | exact (pl_GC s x)]).
  assert (Ge2 : cereg (ccons (ceval Fv (Es s) (Dp s x)) (cenv_shift s Ex))) by (apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Px)) | exact (GX s)]).
  pose proof (cteq_pi_inst _ _ _ _ _ G (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H) xi dvar e Fv s x Re (pl_fill_self s x)) as C; cbv zeta in C.
  assert (C2 : cteq l B1 (ccons (ceval Fv (Es s) (Dp s x)) (Cl s x)) (dcomp (dscons x s) Dg) BF (Es s) (Dp s x)).
  { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Ge2 (GE s) Ge1 (GE s) _ (seq_sym _ _ (Sq s x)) (ceenv_refl _) (seq_refl _)
      (cteq_sym _ _ _ _ _ _ _ (GE s) Ge2 C)).
    apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_sym _ _ (Env s x))]. }
  refine (gty_one_model _ _ _ _ _ _ _ _ _ Ge1 (GE s) C2 (ex_intro _ _ (ex_intro _ _ (conj (DB xi _ _ Px) Hp)))).
Qed.

End Point.

(** * Examples *)

(** A line of functions on booleans has parts at its generic instance. *)
Example gpi_line_parts_bool l rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l (TPi TBool TBool) rho delta Delta A' r r' a t b T B ->
  exists L1 L2, ty_eq [] (dshift_ctx Delta) A' (TPi L1 L2).
Proof.
  intros G H; destruct (gpi_line_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (L1 & L2 & _ & _ & _ & _ & _ & _ & Q & _).
  exists L1, L2; exact Q.
Qed.
