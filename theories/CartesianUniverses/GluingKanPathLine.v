(** The line under [com_path]'s [Λx] in C4's gluing family (Gluing.v): the parts of a
    path line's generic instance ([gpath_line_parts]), and, at the line with its two
    dimensions exchanged, the instance's line glued at each stage ([gx_line]), related
    to the closure ([gx_rel]), and the premises of the composition ([gx_kan]). A path
    applied at a dimension, moved to that line ([gl_path_app]). Part of (n4e4e2) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPath.v (CartesianCircle), whose
    [glued_com_at_path] reads the line from the type's shape. Departure: a line's
    instance is glued to its closure, so its parts are the clause's at the generic
    stage, and every other stage goes through the closure.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingKanAt.
From Loquat.CartesianUniverses Require Import ComPathTyping GluingPathParts NbeSemComplete NbeSemPath.
Import ListNotations.

(** * A path applied at a dimension *)

(** A path glued at a dimension, in the relation of a closure related to its line. *)
Lemma gl_path_app l A a0 a1 E D Gamma X Y E2 D2 Z u c y d : cereg E -> cereg E2 -> creg c ->
  gty_one l (TPath A a0 a1) E D Gamma X -> gl l (TPath A a0 a1) E D Gamma X u c ->
  cteq l A E (dscons y D) Y E2 D2 -> cper Y E2 D2 (cpapp c y) d -> gty l Y E2 D2 Gamma Z ->
  gl l Y E2 D2 Gamma Z (papp u y) d.
Proof.
  intros GE GE2 Rc (P & Q & Dg & Hp) Gu C Pc HZ.
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ Dg) as (PA & EA & HA & SP & _).
  destruct (proj1 (SP _ _) Hp) as (_ & S1 & s0 & s1 & _ & Hparts).
  pose proof (gl_papp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar y GE Rc HA Hparts Gu) as F.
  rewrite dctx_id, tm_dsubst_id in F.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_shift dvar _ GE) GE (ceenv_shift_dvar _ GE)
    (dscons_seq _ _ _ (dcomp_id_l _)) (creg_papp _ _ Rc) (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rc)) F) as R.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE2 C Pc R) as M.
  rewrite Nat.max_id in M; exact (gl_at_type _ _ _ _ _ _ _ _ _ _ GE2 HZ M).
Qed.

(** * The line's parts *)

Section Line.
Variables (l : nat) (A1 : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TPath A1 a0 a1) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dup delta).
Local Notation X := (ty_dsubst dswap A1).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).
Local Notation Sq s := (dcomp s dshift).

Theorem gpath_line_parts : exists L c0 c1 PA EA,
  (forall s y, glu l A1 (cenv_shift s Eg) (dscons y (dcomp s Dg)) (PA s y) (EA s y)) /\
  ty_eq [] (dshift_ctx Delta) A' (TPath L c0 c1) /\ gpath_parts a0 a1 Eg Dg PA EA (dshift_ctx Delta) L c0 c1.
Proof.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P & E & D & Hp).
  rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D) as (PA & EA & DA & SP & _).
  destruct (proj1 (SP _ _) Hp) as (_ & L & c0 & c1 & Q & Ps).
  exists L, c0, c1, PA, EA; split; [exact DA | split; [exact Q | exact Ps]].
Qed.

Variables (L : ty) (c0 c1 : tm) (PA : stage -> dim -> gtype) (EA : stage -> dim -> gterm).
Hypotheses (DA : forall s y, glu l A1 (cenv_shift s Eg) (dscons y (dcomp s Dg)) (PA s y) (EA s y))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TPath L c0 c1))
  (Hp : gpath_parts a0 a1 Eg Dg PA EA (dshift_ctx Delta) L c0 c1).

Local Notation Lx := (ty_dsubst dswap L).
Local Notation Ex s := (cenv_shift s Eg).
Local Notation Sx s x := (dscons x (dcomp s Dg)).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let GE : cereg Eg := cereg_shift dshift _ G.
Let GX s : cereg (Ex s) := cereg_shift s _ GE.

(** * A point of the swapped line *)

Lemma gx_env s : ceenv (Ex s) (Es (Sq s)).
Proof. exact (ceenv_shift_comp _ _ _ G). Qed.

Lemma gx_later s i : dsubst s (dsubst dshift (delta i)) = dsubst (Sq s) (delta i).
Proof. now rewrite dsubst_comp. Qed.

Lemma gx_stage s x : seq (Sx s x) (dscons x (dscons (s 0) (dcomp (Sq s) delta))).
Proof. intros [| [| i]]; [reflexivity | reflexivity | exact (gx_later s i)]. Qed.

Lemma gx_swap s x : seq (dcomp (Sx s x) dswap) (dscons (s 0) (Dp (Sq s) x)).
Proof. intros [| [| i]]; [reflexivity | reflexivity | exact (gx_later s i)]. Qed.

Lemma gx_point_env s x : ceenv (cenv_shift (dscons x (Sq s)) Eg) (Es (Sq s)).
Proof.
  refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G _)).
  intros i; reflexivity.
Qed.

Lemma gx_point_stage s x y : seq (dscons y (dcomp (dscons x (Sq s)) Dg)) (dscons y (Dp (Sq s) x)).
Proof. intros [| [| i]]; [reflexivity | reflexivity |]; exact (dsubst_dscons_shift _ _ _). Qed.

Lemma gx_ctx0 s : dctx (Sq s) Delta = dctx s (dshift_ctx Delta).
Proof. rewrite <- (dctx_dshift Delta), dctx_comp; reflexivity. Qed.

Lemma gx_ctx s x : dctx (dscons x (Sq s)) (dshift_ctx Delta) = dctx s (dshift_ctx Delta).
Proof. rewrite dctx_dscons_dshift; exact (gx_ctx0 s). Qed.

Lemma gx_ty s x : ty_dsubst (dscons x s) Lx = ty_dsubst (dscons (s 0) (dscons x (Sq s))) L.
Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| [| i]]; reflexivity. Qed.

(** The line at a point, related to the swapped line there. *)
Lemma gx_self s x y : cteq l A1 (Es s) (dscons y (Dp s x)) A1 (Es s) (dscons y (Dp s x)).
Proof.
  exact (cteq_path_line _ _ _ _ _ _ _ _ _ _ _ y (GS s) (GS s) (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H s x)).
Qed.

Lemma gx_cteq s x : cteq l A1 (Es (Sq s)) (dscons (s 0) (Dp (Sq s) x)) X (Ex s) (Sx s x).
Proof.
  apply cteq_dsubst_r; [apply GS | apply GX |].
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS _) (GS _) (GS _) (GX s) (ceenv_refl _) (seq_refl _)
    (ceenv_sym _ _ (gx_env s)) (seq_sym _ _ (gx_swap s x)) (gx_self (Sq s) x (s 0))).
Qed.

Lemma gx_cper s x c c' : cper A1 (Es (Sq s)) (dscons (s 0) (Dp (Sq s) x)) c c' <-> cper X (Ex s) (Sx s x) c c'.
Proof.
  rewrite (cper_ty_dsubst_seq _ _ _ _ _ _ _ (GX s) (gx_swap s x)).
  split; [exact (cper_eenv _ _ _ _ _ _ _ (GS _) (GX s) (ceenv_sym _ _ (gx_env s)) (seq_refl _))
         | exact (cper_eenv _ _ _ _ _ _ _ (GX s) (GS _) (gx_env s) (seq_refl _))].
Qed.

(** * The swapped line *)

Lemma gy_line s x : gty_one l A1 (Es (Sq s)) (dscons (s 0) (Dp (Sq s) x)) (dctx s (dshift_ctx Delta))
  (ty_dsubst (dscons x s) Lx).
Proof.
  pose proof (proj1 Hp (dscons x (Sq s)) (s 0)) as Pt.
  rewrite gx_ctx, <- gx_ty in Pt.
  exact (gty_one_ext _ _ _ _ _ _ _ _ (GX _) (GS _) (gx_point_env s x) (gx_point_stage s x (s 0))
    (ex_intro _ _ (ex_intro _ _ (conj (DA _ _) Pt)))).
Qed.

Theorem gx_line s x : gty_one l X (Ex s) (Sx s x) (dctx s (dshift_ctx Delta)) (ty_dsubst (dscons x s) Lx).
Proof. exact (gty_one_model _ _ _ _ _ _ _ _ _ (GS _) (GX s) (gx_cteq s x) (gy_line s x)). Qed.

Lemma gx_gty s x : gty l X (Ex s) (Sx s x) (dctx s (dshift_ctx Delta)) (ty_dsubst (dscons x s) Lx).
Proof. exact (gty_of_stages _ _ _ _ _ _ GE gx_line s x). Qed.

(** A path glued at a point of the line, applied at its other dimension. *)
Theorem gx_app s x u c d : creg c ->
  gl l (TPath A1 a0 a1) (Es (Sq s)) (Dp (Sq s) x) (dctx s (dshift_ctx Delta)) (ty_dsubst (dscons x (Sq s)) A') u c ->
  cper X (Ex s) (Sx s x) (cpapp c (s 0)) d ->
  gl l X (Ex s) (Sx s x) (dctx s (dshift_ctx Delta)) (ty_dsubst (dscons x s) Lx) (papp u (s 0)) d.
Proof.
  intros Rc Gu Pd.
  pose proof (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H (Sq s) x) as Hl.
  rewrite gx_ctx0 in Hl.
  exact (gl_path_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS _) (GX s) Rc Hl Gu (gx_cteq s x) Pd (gx_gty s x)).
Qed.

(** * The line's relation to the closure *)

Theorem gx_rel : gty_rel (dshift_ctx (dshift_ctx Delta)) Lx X (cenv_shift dshift Eg) (dup Dg).
Proof.
  pose proof (gty_rel_conv _ _ _ _ _ _ GE QL (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hr.
  intros tau xi Theta Hxi HT.
  set (t0 := dscons (tau 0) (fun n => tau (S (S n)))).
  assert (Hc : dctx t0 (dshift_ctx Delta) = dctx tau (dshift_ctx (dshift_ctx Delta))).
  { unfold t0; rewrite dctx_dscons_dshift, <- (dctx_dshift (dshift_ctx Delta)), <- (dctx_dshift Delta), !dctx_comp.
    apply map_ext; intros Y; apply ty_dsubst_ext; intros i; reflexivity. }
  rewrite <- Hc in Hxi.
  destruct (Hr t0 xi Theta Hxi HT) as (k & C); cbn [ty_dsubst ty_ren] in C.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  assert (Gr : cereg (cenv_ren xi (cenv_shift t0 Eg))) by (apply cereg_ren, cereg_shift, GE).
  pose proof (cteq_path_line _ _ _ _ _ _ _ _ _ _ _ (tau 1) GT Gr C) as C1.
  exists k.
  assert (Ety : ty_ren xi (ty_dsubst tau Lx) = ty_dsubst (dscons (tau 1) dvar) (ty_ren xi (ty_dsubst (dup t0) L))).
  { rewrite ty_dsubst_ren, !ty_dsubst_comp; f_equal; apply ty_dsubst_ext; intros [| i]; [reflexivity |].
    unfold dcomp, dup; cbn [dscons]; refine (eq_trans _ (eq_sym (eq_trans (dsubst_dscons_shift _ _ _) (dsubst_id _)))).
    destruct i; reflexivity. }
  rewrite Ety.
  apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ GT (cereg_ren _ _ (cereg_shift _ _ (cereg_shift _ _ GE))))).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GT Gr GT (cereg_ren _ _ (cereg_shift _ _ (cereg_shift _ _ GE))) (ceenv_refl _)
    (seq_sym _ _ (dcomp_id_l _)) _ _ C1).
  - apply ceenv_ren.
    refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ G _)
      (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_shift _ _ _ (ceenv_shift_comp _ _ _ G)) (ceenv_shift_comp _ _ _ G))))).
    intros i; reflexivity.
  - intros [| [| i]]; [reflexivity | reflexivity |].
    unfold dcomp, dup, t0; cbn; rewrite !dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

(** * The premises of the composition *)

Lemma gx_dim q : dsubst Dg (dshift_dim q) = dshift_dim (dsubst delta q).
Proof. unfold dshift_dim; rewrite !dsubst_comp; apply dsubst_ext; intros; reflexivity. Qed.

Lemma gx_cof : csubst Dg (com_path_cof a) = com_path_cof (csubst delta a).
Proof. unfold com_path_cof, cshift; cbn; rewrite !csubst_comp; reflexivity. Qed.

Theorem gx_kan : kan_ok [] (dshift_ctx Delta) Lx (dsubst Dg (dshift_dim r)) (dsubst Dg (dshift_dim r'))
  (csubst Dg (com_path_cof a)) (com_path_tube c0 c1 (csubst delta a) t) (com_path_base b).
Proof.
  rewrite !gx_dim, gx_cof.
  exact (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL)).
Qed.

End Line.
