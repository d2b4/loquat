(** The equivalence and the point of the extension of the fiber in the incoherent composition at a
    Glue line ([icom_glue], ComGlue.v), in C4's gluing family (Gluing.v): at a stage where the line's
    cofibration holds at the target, the instance's equivalence at the target and the composition of
    the [unglue]s hold [gequiv_point] against the closure's ([gequiv_point_target]), and the equivalence
    has its normal form at the closure at the target ([gequiv_nf_target]). Part (n4e5c5a) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following the opening of C3's GluingIcomFiberAt.v (CartesianCircle),
    [rglued_icom_fiber_at], which reads the same parts from the Glue line's shape. Departure: a line's
    instance is glued to its closure, so the parts are the clause's at the generic stage
    ([gglue_parts]), moved to the target at [dscons x s], and from a closure at a point to its instance
    at the stage along the model ([gl_point_ty1], [gty_point_ty1], [gty_rel_point_ty1]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingIcomTubeAt GluingEquivPoint.
From Loquat.CartesianUniverses Require Import GluingKanTieValid GluingGlueStage GluingPathParts GluingTieUnglue NbeKanGlueClauses NbeKanExt NbeSemComplete.
Import ListNotations.

(** * A closure at a point, read at its instance *)

Lemma seq_point D r : seq (dcomp D (dscons r dvar)) (dscons (dsubst D r) D).
Proof. intros [| i]; reflexivity. Qed.

Lemma cteq_point_ty1 l X r E D : cereg E ->
  cteq l X E (dscons (dsubst D r) D) X E (dscons (dsubst D r) D) ->
  cteq l X E (dscons (dsubst D r) D) (ty_dsubst1 r X) E D.
Proof.
  intros G C; apply (cteq_dsubst_r _ _ _ _ _ _ _ _ G G).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G G G (ceenv_refl _) (seq_refl _) (ceenv_refl _) (seq_sym _ _ (seq_point D r)) C).
Qed.

Lemma gl_point_ty1 l X r E D Gamma Y u c c' : cereg E ->
  cteq l X E (dscons (dsubst D r) D) X E (dscons (dsubst D r) D) ->
  cper X E (dscons (dsubst D r) D) c c' ->
  gl l X E (dscons (dsubst D r) D) Gamma Y u c -> gl l (ty_dsubst1 r X) E D Gamma Y u c'.
Proof.
  intros G C P H.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_point_ty1 _ _ _ _ _ G C) (proj2 (cper_ty1 _ _ _ _ _ _ G) P) H) as M.
  rewrite Nat.max_id in M; exact M.
Qed.

Lemma gty_point_ty1 l X r E D Gamma Y : cereg E ->
  cteq l X E (dscons (dsubst D r) D) X E (dscons (dsubst D r) D) ->
  gty l X E (dscons (dsubst D r) D) Gamma Y -> gty l (ty_dsubst1 r X) E D Gamma Y.
Proof.
  intros G C H sigma.
  pose proof (cereg_shift sigma _ G) as Gs.
  exact (gty_one_model _ _ _ _ _ _ _ _ _ Gs Gs (cteq_shift _ _ _ _ _ _ _ sigma G G (cteq_point_ty1 _ _ _ _ _ G C)) (H sigma)).
Qed.

Lemma gty_rel_point_ty1 X r E D Gamma Y : cereg E ->
  gty_rel Gamma Y X E (dscons (dsubst D r) D) -> gty_rel Gamma Y (ty_dsubst1 r X) E D.
Proof.
  intros G H tau xi Del Hxi HD.
  destruct (H tau xi Del Hxi HD) as (k & C); exists k.
  pose proof (cereg_cenv_ctx Del (fun n => n)) as GD.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  apply (cteq_dsubst_r _ _ _ _ _ _ _ _ GD Gx).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GD Gx GD Gx (ceenv_refl _) (seq_refl _) (ceenv_refl _) _ C).
  intros [| i]; unfold dcomp; cbn [dscons]; [apply eq_sym, dsubst_dcomp | reflexivity].
Qed.

Section Point.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (H : gcom_prem l (TGlue c0 T0 f0 B0) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dup delta).
Local Notation Gg := (dshift_ctx Delta).

Variables (a' : cof) (T' : ty) (f' : tm) (B' : ty) (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype)
  (ET : stage -> gterm) (PF : stage -> gtype) (EF : stage -> gterm).
Hypotheses (DB : forall s, glu l B0 (cenv_shift s Eg) (dcomp s Dg) (PB s) (EB s))
  (DT : forall s, decide [] (csubst (dcomp s Dg) c0) = true -> glu l T0 (cenv_shift s Eg) (dcomp s Dg) (PT s) (ET s))
  (DF : forall s, decide [] (csubst (dcomp s Dg) c0) = true ->
     glu l (equiv T0 B0) (cenv_shift s Eg) (dcomp s Dg) (PF s) (EF s))
  (QL : ty_eq [] Gg A' (TGlue a' T' f' B'))
  (Pa : gglue_parts c0 T0 f0 B0 Eg Dg PB PT EF Gg a' T' f' B').
Hypotheses (KB : forall s, ckan_at l B0 B0 (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta))
  (GK : forall s, gkan l B0 (cenv_shift s rho) (dcomp s delta)).
Let KB0 : ckan_at l B0 B0 rho rho delta := ckan_at_dvar _ _ _ _ _ _ G G (KB dvar).
Variable (s : stage).
Hypothesis (Hon : decide [] (csubst (dcomp s delta) (csubst1 r' c0)) = true).

Local Notation E := (cenv_shift s rho).
Local Notation D := (dcomp s delta).
Local Notation x := (dsubst (dcomp s delta) r').
Local Notation Z := (dscons (dsubst (dcomp s delta) r') (dcomp s delta)).
Local Notation s0 := (dscons (dsubst (dcomp s delta) r') s).
Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').
Local Notation Vc := (com B0 r r' a (unglue c0 f0 T) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B)).
Local Notation vi := (com B' r1 r2 (csubst delta a) (unglue a' f' t) (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b)).

Let GE : cereg E := cereg_shift s _ G.
Let GZ : cereg (cenv_shift s0 Eg) := cereg_shift _ _ (cereg_shift _ _ G).
Let HonZ : decide [] (csubst Z c0) = true := eq_trans (eq_sym (decide_csubst1 _ _ _)) Hon.
Let HonG : decide [] (csubst (dcomp s0 Dg) c0) = true := eq_trans (gu_on _ _ _ _) HonZ.
Let Er : ceenv (cenv_shift s0 Eg) E := gu_env rho G s _.
Let Ed : seq (dcomp s0 Dg) Z := gu_seq delta s _.
Let Hh : ic_hyps l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' a a T T B B := gu_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H.
Let Eq0 : x = dsubst s r2 := dsubst_dcomp s delta r'.

Let ctx_at : dctx s0 Gg = dctx s Delta := dctx_dscons_dshift _ _ _.

Let CT : cteq l T0 E Z T0 E Z.
Proof.
  pose proof Hh as ((_ & _ & _ & M4 & _) & _).
  exact (cteq_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE HonZ HonZ (M4 s _)).
Qed.

Let CB : cteq l B0 E Z B0 E Z.
Proof. pose proof Hh as (_ & M & _); exact (M s _). Qed.

Let Prem := gglue_unglue_prem l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H a' T' f' B' PB EB PT ET PF EF DB DT DF QL Pa KB0.

Let SZ : seq (dcomp s (dscons r2 delta)) Z.
Proof. intros [| i]; [symmetry; exact Eq0 | reflexivity]. Qed.

Let PV : cper B0 E Z (ceval Vc E D) (ceval Vc E D).
Proof.
  exact (cper_eenv _ _ _ _ _ _ _ GE GE (ceenv_refl _) SZ
    (cper_shift_eval _ _ _ _ _ _ _ _ _ s G G G (gcom_self _ _ _ _ _ _ _ _ _ _ _ _ _ G Prem))).
Qed.

Let PF0 : cper (equiv T0 B0) E Z (ceval f0 E Z) (ceval f0 E Z).
Proof. pose proof Hh as (_ & _ & _ & M); exact (M s _ HonZ). Qed.

Let PF1 : cper (equiv T0 B0) E Z (ceval f0 E Z) (ceval (tm_dsubst1 r' f0) E D).
Proof. exact (cper_r_tm1 _ _ _ _ _ _ _ _ GE GE (creg_eval _ _ _ GE) PF0). Qed.

Let Eeq X Y : equiv (ty_dsubst1 r' X) (ty_dsubst1 r' Y) = ty_dsubst1 r' (equiv X Y).
Proof. unfold ty_dsubst1; rewrite ty_dsubst_equiv; reflexivity. Qed.

Let Ei : ty_dsubst s0 (equiv T' B') = equiv (ty_dsubst s (ty_dsubst1 r2 T')) (ty_dsubst s (ty_dsubst1 r2 B')).
Proof. rewrite ty_dsubst_equiv, <- !(ty_dsubst_at s _ r2 _ Eq0); reflexivity. Qed.

Let parts_on : gequiv_tie T0 f0 B0 E Z (dctx s Delta)
  (equiv (ty_dsubst s (ty_dsubst1 r2 T')) (ty_dsubst s (ty_dsubst1 r2 B'))) (tm_dsubst s (tm_dsubst1 r2 f')).
Proof.
  pose proof Pa as (_ & _ & _ & P4).
  destruct (P4 _ HonG) as (_ & _ & Yt & _).
  rewrite Ei, ctx_at, <- (tm_dsubst_at s _ r2 _ Eq0) in Yt.
  exact (gequiv_tie_eenv _ _ _ _ _ _ _ _ _ _ GZ GE Er Ed Yt).
Qed.

Let GEg : cereg Eg := cereg_shift dshift _ G.

Let CE : cteq l (equiv T0 B0) E Z (equiv T0 B0) E Z.
Proof.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & M & _).
  destruct (M dshift (dvar 0)) as (R & D0).
  destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (gu_off _ _ Hoff) (gu_off _ _ Hoff) D0) as (_ & _ & HE).
  destruct (HE s0 HonG) as (RE & DE & _).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GZ GZ GE GE Er Ed Er Ed (ex_intro _ RE DE)).
Qed.

Let GTz : gty l T0 (cenv_shift s0 Eg) (dcomp s0 Dg) (dctx s0 Gg) (ty_dsubst s0 T').
Proof.
  intros sigma; pose proof Pa as (_ & _ & _ & P4).
  assert (Hs : decide [] (csubst (dcomp (dcomp sigma s0) Dg) c0) = true)
    by exact (decide_comp_on _ _ _ _ (decide_later _ _ sigma HonG)).
  destruct (P4 _ Hs) as (Pt & _).
  exists (PT (dcomp sigma s0)), (ET (dcomp sigma s0)); split.
  - exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ GEg) (cereg_shift _ _ GZ) (ceenv_sym _ _ (ceenv_shift_comp sigma s0 Eg GEg))
      (dcomp_assoc sigma s0 Dg) (DT _ Hs)).
  - rewrite dctx_comp, ty_dsubst_comp; exact Pt.
Qed.

(** The equivalence and the point of the extension's fiber, where the Glue line's cofibration holds
    at the target: the part at the generic stage, and the composition of the [unglue]s. *)
Theorem gequiv_point_target : gequiv_point l (ty_dsubst s (ty_dsubst1 r2 T')) (ty_dsubst s (ty_dsubst1 r2 B'))
  (tm_dsubst s (tm_dsubst1 r2 f')) (tm_dsubst s vi) (ty_dsubst1 r' T0) (ty_dsubst1 r' B0) (tm_dsubst1 r' f0) Vc E D (dctx s Delta).
Proof.
  pose proof parts_on as (Rf & Yf).
  constructor.
  - rewrite Eeq; exact (cteq_ty1 _ _ _ _ _ _ _ GE GE CE).
  - rewrite Eeq; exact (proj2 (cper_ty1 _ _ _ _ _ _ GE) (cper_l_tm1 _ _ _ _ _ _ _ _ GE GE (creg_eval _ _ _ GE) PF1)).
  - apply (gty_point_ty1 _ _ _ _ _ _ _ GE CT).
    rewrite (ty_dsubst_at s _ r2 _ Eq0), <- ctx_at.
    exact (gty_ext _ _ _ _ _ _ _ _ GZ GE Er Ed GTz).
  - apply (gty_point_ty1 _ _ _ _ _ _ _ GE CB).
    rewrite (ty_dsubst_at s _ r2 _ Eq0), <- ctx_at.
    exact (gty_ext _ _ _ _ _ _ _ _ GZ GE Er Ed (gty_dsubst _ s0 _ _ _ _ _ GEg (gglue_parts_gty l c0 T0 f0 B0 Eg Dg PB EB PT EF DB _ _ _ _ _ Pa))).
  - rewrite Eeq; apply (gl_point_ty1 _ _ _ _ _ _ _ _ _ _ GE CE PF1).
    rewrite <- Ei, <- ctx_at, (tm_dsubst_at s _ r2 _ Eq0).
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ GZ GE Er Ed (creg_eval _ _ _ GE) (comp_eq_eval _ _ _ _ _ Er Ed)
      (gglue_parts_equiv l c0 T0 f0 B0 Eg Dg PB PT PF EF GEg DF _ _ _ _ _ s0 Pa HonG)).
  - split.
    + rewrite Eeq; exact (gty_rel_point_ty1 _ _ _ _ _ _ GE Rf).
    + exact (gtie_along _ _ _ _ _ _ _ _ GE Rf PF1 Yf).
  - apply (gl_point_ty1 _ _ _ _ _ _ _ _ _ _ GE CB PV).
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ GE GE (ceenv_refl _) SZ (creg_eval _ _ _ GE) (comp_eq_shift_eval _ _ _ _ G)
      (gl_dsubst _ s _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (gcom_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G GK KB Prem))).
  - exact (gtie_eval_stage _ _ _ _ _ _ s G (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G Prem)).
  - exact (proj2 (cper_ty1 _ _ _ _ _ _ GE) PV).
Qed.

(** The equivalence's normal form at the closure at the target. *)
Theorem gequiv_nf_target : gequiv_nf (ty_dsubst1 r' T0) (tm_dsubst1 r' f0) (ty_dsubst1 r' B0) E D (dctx s Delta)
  (equiv (ty_dsubst s (ty_dsubst1 r2 T')) (ty_dsubst s (ty_dsubst1 r2 B'))) (tm_dsubst s (tm_dsubst1 r2 f')).
Proof.
  pose proof Pa as (_ & _ & _ & P4).
  destruct (P4 _ HonG) as (_ & _ & _ & Yn).
  rewrite Ei, ctx_at, <- (tm_dsubst_at s _ r2 _ Eq0) in Yn.
  pose proof (gequiv_nf_eenv _ _ _ _ _ _ _ _ _ _ Er Ed Yn) as N.
  pose proof (cteq_point_ty1 _ _ _ _ _ GE CE) as (R & DR).
  rewrite <- Eeq in DR.
  exact (proj1 (gequiv_nf_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE DR (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ GE GE DR) PF1)) N).
Qed.

End Point.

(** * Examples *)

(** A type glued to the booleans at a point is glued to their instance at the stage. *)
Example gty_point_ty1_bool l r E D Gamma Y : cereg E ->
  cteq l TBool E (dscons (dsubst D r) D) TBool E (dscons (dsubst D r) D) ->
  gty l TBool E (dscons (dsubst D r) D) Gamma Y -> gty l (ty_dsubst1 r TBool) E D Gamma Y.
Proof. apply gty_point_ty1. Qed.
