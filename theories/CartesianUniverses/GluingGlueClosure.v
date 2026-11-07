(** A Glue type at one closure in C4's gluing family: given its parts at the closure's later stages
    ([gglue_given], GluingGlueAt.v), which move to any later stage ([gglue_given_later]), the instance is
    glued to the closure at every later stage ([gty_glue_given]), as its part where the cofibration holds
    and by the clause its parts make off it. Part (n4e6d1) of C4's Norm (docs/plans/c4-norm.md), for a
    composition in a universe, whose equivalence is known at one closure and not at a rule's instance.

    Source: Written here, following C3's GluingGlue.v (CartesianCircle), at one closure instead of a
    rule's instance. GluingGlueForm.v's [gsem_W_glue] reads it.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Stages.
From Loquat.CartesianUniverses Require Export GluingGlueAt.
From Loquat.CartesianUniverses Require Import GluingKan GluingReflect NbeKanIcomX NbeSemComplete.
Import ListNotations.

(** * The parts at a later stage *)

Theorem gglue_given_later l a T f B rho delta Delta T' f' B' s0 : cereg rho ->
  gglue_given l a T f B rho delta Delta T' f' B' ->
  gglue_given l a T f B (cenv_shift s0 rho) (dcomp s0 delta) (dctx s0 Delta) (ty_dsubst s0 T') (tm_dsubst s0 f') (ty_dsubst s0 B').
Proof.
  intros Gr Hv.
  assert (Eq : forall s, ty_dsubst s (equiv (ty_dsubst s0 T') (ty_dsubst s0 B')) = ty_dsubst (dcomp s s0) (equiv T' B')).
  { intros s; rewrite <- ty_dsubst_equiv, ty_dsubst_comp; reflexivity. }
  assert (Qs : forall s, seq (dcomp (dcomp s s0) delta) (dcomp s (dcomp s0 delta))) by (intros s i; apply dcomp_assoc).
  assert (Hc : forall s, decide [] (csubst (dcomp s (dcomp s0 delta)) a) = true -> decide [] (csubst (dcomp (dcomp s s0) delta) a) = true).
  { intros s Hd; rewrite (Stages.csubst_seq _ _ a (Qs s)); exact Hd. }
  pose proof (fun s => cereg_shift (dcomp s s0) _ Gr) as G1.
  pose proof (fun s => cereg_shift s _ (cereg_shift s0 _ Gr)) as G2.
  pose proof (fun s => ceenv_later s s0 rho Gr) as Ee.
  pose proof (fun s => comp_eq_eval f _ _ _ _ (Ee s) (Qs s)) as Ef.
  constructor; intros s Hd; pose proof (Hc s Hd) as Hd1; rewrite ?Eq, ?dctx_comp, ?ty_dsubst_comp, ?tm_dsubst_comp.
  - exact (gty_ext _ _ _ _ _ _ _ _ (G1 s) (G2 s) (Ee s) (Qs s) (gv_ty _ _ _ _ _ _ _ _ _ _ _ Hv _ Hd1)).
  - exact (gty_ext _ _ _ _ _ _ _ _ (G1 s) (G2 s) (Ee s) (Qs s) (gv_equiv _ _ _ _ _ _ _ _ _ _ _ Hv _ Hd1)).
  - destruct (gv_fun _ _ _ _ _ _ _ _ _ _ _ Hv _ Hd1) as (k & H); exists k.
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ (G1 s) (G2 s) (Ee s) (Qs s) (creg_eval _ _ _ (G2 s)) (Ef s) H).
  - exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (G2 s)) (Ef s) (gv_tie _ _ _ _ _ _ _ _ _ _ _ Hv _ Hd1)).
  - exact (cper_shift_comp _ _ _ _ _ _ _ _ _ Gr (Ef s) (Ef s) (creg_eval _ _ _ (G2 s)) (creg_eval _ _ _ (G2 s)) (gv_per _ _ _ _ _ _ _ _ _ _ _ Hv _ Hd1)).
  - exact (gty_rel_eenv _ _ _ _ _ _ _ (G1 s) (G2 s) (Ee s) (Qs s) (gv_rel _ _ _ _ _ _ _ _ _ _ _ Hv _ Hd1)).
Qed.

(** * The type at the closure *)

Section Closure.
Variables (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage)
  (Delta : list ty) (T' : ty) (f' : tm) (B' : ty).
Hypotheses (Gr : cereg rho) (Hv : gglue_given l a T f B rho delta Delta T' f' B')
  (IB : gty l B rho delta Delta B')
  (HW : wf_ty [] Delta (TGlue (csubst delta a) T' f' B'))
  (HR : gty_rel Delta (TGlue (csubst delta a) T' f' B') (TGlue a T f B) rho delta).

Let HD : wf_ctx [] Delta := wf_ty_wf_ctx _ _ _ HW.

(** On the cofibration, the type is its part. *)
Lemma gty_one_given_on : decide [] (csubst delta a) = true ->
  gty_one l (TGlue a T f B) rho delta Delta (TGlue (csubst delta a) T' f' B').
Proof.
  intros Hd.
  assert (Hd1 : decide [] (csubst (dcomp dvar delta) a) = true)
    by (rewrite (Stages.csubst_seq _ _ a (dcomp_id_l delta)); exact Hd).
  destruct (gty_at _ _ _ _ _ _ (cereg_shift _ _ Gr) (gv_ty _ _ _ _ _ _ _ _ _ _ _ Hv _ Hd1)) as (P & E & D & Hp).
  rewrite dctx_id, ty_dsubst_id in Hp.
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l delta) D) as D1.
  exists P, E; split; [exact (glu_glue_on _ _ _ _ _ _ _ _ _ _ Hd D1) |].
  refine (proj1 (glu_conv l (gels l) (fun k _ => gels_conv l k) _ _ _ _ _ D1 Gr) _ _ _ Hp _).
  exact (TE_sym _ _ _ _ (TE_glue_face _ _ _ _ _ _ HW (decide_sound _ _ Hd))).
Qed.

(** Off it, the clause of its parts. *)
Lemma gty_one_given_off : decide [] (csubst delta a) = false ->
  gty_one l (TGlue a T f B) rho delta Delta (TGlue (csubst delta a) T' f' B').
Proof.
  intros Hd.
  destruct (gglue_given_clause _ _ _ _ _ _ _ _ _ _ _ Gr Hv IB) as (DB & DT & _ & Hp & Dg).
  eexists; eexists; split; [exact (Dg Hd) |].
  split; [| do 4 eexists; split; [exact (TE_refl _ _ _ HW) | exact Hp]].
  pose proof (cereg_cenv_ctx Delta (fun n => n)) as GE.
  destruct (gty_rel_id _ _ _ _ _ Gr HD HR) as (k & C).
  destruct (cteq_crbty _ _ _ _ _ _ _ Gr GE (cteq_sym _ _ _ _ _ _ _ GE Gr C)) as (N & Rn & _).
  destruct (gglue_parts_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hd DB DT HW Rn Hp) as (S' & s & X & E & Ng).
  subst N; eexists; split; [exact Rn | split; [exact (nt_glue _ _ _ _ _ _ _ _ _ Ng) |]].
  exact (gty_rel_nbety _ _ _ _ _ _ Gr HD HR Rn).
Qed.

Lemma gty_one_glue_given : gty_one l (TGlue a T f B) rho delta Delta (TGlue (csubst delta a) T' f' B').
Proof.
  destruct (decide [] (csubst delta a)) eqn:Hd; [exact (gty_one_given_on Hd) | exact (gty_one_given_off Hd)].
Qed.

End Closure.

(** The instance is glued to the closure at every later stage. *)
Theorem gty_glue_given l a T f B rho delta Delta T' f' B' : cereg rho ->
  gglue_given l a T f B rho delta Delta T' f' B' -> gty l B rho delta Delta B' ->
  wf_ty [] Delta (TGlue (csubst delta a) T' f' B') ->
  gty_rel Delta (TGlue (csubst delta a) T' f' B') (TGlue a T f B) rho delta ->
  gty l (TGlue a T f B) rho delta Delta (TGlue (csubst delta a) T' f' B').
Proof.
  intros Gr Hv IB HW HR s.
  pose proof (gty_rel_dsubst s _ _ _ _ _ Gr HR) as HR1.
  pose proof (proj1 (proj2 judg_dsubst) _ _ _ HW s) as HW1.
  cbn [ty_dsubst] in HR1, HW1 |- *; rewrite csubst_comp in HR1, HW1 |- *.
  exact (gty_one_glue_given _ _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ Gr) (gglue_given_later _ _ _ _ _ _ _ _ _ _ _ s Gr Hv)
    (gty_dsubst _ s _ _ _ _ _ Gr IB) HW1 HR1).
Qed.

(** * Examples *)

(** At a cofibration that holds at no stage, the parts are given by no judgment. *)
Example gglue_given_bot l T f B rho delta Delta T' f' B' :
  gglue_given l (ceq d0 d1) T f B rho delta Delta T' f' B'.
Proof. constructor; intros s Hd; discriminate Hd. Qed.
