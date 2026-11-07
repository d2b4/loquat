(** The glued substitutions at which C4's induction on [gs1] reads its motive (GluingS1indIh.v's
    [s1ind_ih]): a glued substitution extended by a scrutinee glued at the circle at every stage
    and tied to its computation ([genv_s1_ext]), which needs no more of the scrutinee, since a
    term glued at the circle at every stage is glued there ([gl_s1_of]). So at a stuck
    composition, glued and tied, the substitution moved to each stage and extended by the
    composition's base ([genv_stuck_base]), and moved to each point of the tube where the
    cofibration holds and extended by the tube ([genv_stuck_tube]): there the induction
    hypotheses at the base and the tube apply. Part (n4d7b3d2a) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, after C3's GluingS1indHcomCase.v ([rglued_s1ind_comt_tube_ih] and
    [glued_s1ind_comt_base_ih], CartesianCircle), which glue the tube and the base at each stage
    from the scrutinee's gluing; here they are also tied, by GluingS1Stuck.v.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingS1indIh.
From Loquat.CartesianUniverses Require Import GluingS1Stuck NbeSemComplete KanTyping NbeSbS1 NbeGlueCodes.
Import ListNotations.

(** * A glued substitution extended at the circle *)

(** A term glued at the circle at every stage is glued there. *)
Lemma gl_s1_of l rho delta Delta u X : wf_ctx [] Delta -> creg X ->
  (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma u) (comp_shift sigma X)) ->
  gl l TS1 rho delta Delta TS1 u X.
Proof.
  intros HD RX H sigma.
  eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
  split; [| exact (H sigma)].
  exact (conj (creg_shift _ _ RX) (conj (gs1_typed _ _ _ (H sigma)) (tyof_s1_self _ _ _ (wf_ctx_dsubst _ _ HD)))).
Qed.

(** A glued substitution extended by a scrutinee glued at the circle at every stage and tied to
    its computation. *)
Theorem genv_s1_ext phi Gamma Delta tau rho delta u X : genv phi Gamma Delta tau rho delta -> creg X ->
  gtie Delta TS1 u X -> (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma u) (comp_shift sigma X)) ->
  genv phi (TS1 :: Gamma) Delta (scons u tau) (ccons X rho) delta.
Proof.
  intros Hg RX Y H; pose proof Hg as (_ & HG & HD & Gr & _).
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gi.
  pose proof (gtie_id _ _ _ _ HD RX Y) as P0.
  pose proof (cper_trans _ _ _ _ _ _ Gi (cper_sym _ _ _ _ _ Gi P0) P0) as P1.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gi Gr (cteq_s1 0 _ _ rho delta)) P1) as P.
  exact (genv_cons _ _ _ _ _ _ _ _ _ 0 Hg (W_s1 _ _ HG) P Y (gl_s1_of 0 _ _ _ _ _ HD RX H)).
Qed.

(** * At a stuck composition *)

Section Stuck.

Variables (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage)
  (u : tm) (X : comp) (r r' : dim) (a : cof) (t b : tm).
Hypotheses (Hg : genv phi Gamma Delta tau rho delta) (RX : creg X) (Hc : chcom X r r' a)
  (Y : gtie Delta TS1 u X) (Ha : decide [] a = false) (Hu : tm_eq [] Delta u (com TS1 r r' a t b) TS1)
  (HK : kan_ok [] Delta TS1 r r' a t b)
  (Ht : forall theta, decide [] (csubst theta (cshift a)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X)))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X))).

Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).

(** The substitution at each stage, extended by the base. *)
Theorem genv_stuck_base sigma : genv phi (TS1 :: Gamma) (dctx sigma Delta)
  (scons (tm_dsubst sigma b) (fun n => tm_ren (fun k => k) (tm_dsubst sigma (tau n))))
  (ccons (comp_shift sigma (chbase X)) (cenv_ren (fun k => k) (cenv_shift sigma rho))) (dcomp sigma delta).
Proof.
  pose proof (proj2 (creg_tube_base _ RX)) as Rb.
  apply genv_s1_ext; [exact (genv_stage sigma _ _ _ _ _ _ Hg) | exact (creg_shift _ _ Rb) | |].
  - pose proof (gtie_later sigma (fun k => k) _ _ _ _ _ (ren_ok_id _) Rb
      (gtie_stuck_base Delta u X r r' a HD RX Hc Y t b Ha Hu HK)) as Y1.
    rewrite tm_ren_id in Y1.
    exact (gtie_ext _ _ _ _ _ (creg_shift _ _ Rb) (comp_eq_ren_id _) Y1).
  - intros s; rewrite dctx_comp, tm_dsubst_comp.
    exact (gs1_ext _ _ _ (Hb (dcomp s sigma)) _ (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rb))).
Qed.

(** The substitution at each point of the tube where the cofibration holds, extended by the
    tube. *)
Theorem genv_stuck_tube s x : Semantics.sat s a -> genv phi (TS1 :: Gamma) (dctx s Delta)
  (scons (tm_dsubst (dscons x s) t) (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n))))
  (ccons (comp_shift (dscons x s) (chtube X)) (cenv_ren (fun k => k) (cenv_shift s rho))) (dcomp s delta).
Proof.
  intros Hs; pose proof (proj1 (creg_tube_base _ RX)) as Rt.
  apply genv_s1_ext; [exact (genv_stage s _ _ _ _ _ _ Hg) | exact (creg_shift _ _ Rt) | |].
  - exact (gtie_stuck_tube Delta u X r r' a HD RX Hc Y t b Ha Hu HK s x Hs).
  - intros s'.
    assert (Hd : decide [] (csubst (dscons (dsubst s' x) (dcomp s' s)) (cshift a)) = true)
      by (apply (proj2 (decide_csubst _ _)), (proj2 (Semantics.sat_cshift _ _)); exact (sat_later _ _ _ Hs)).
    pose proof (Ht _ Hd) as T0; rewrite dctx_dscons_dshift in T0.
    rewrite dctx_comp, tm_dsubst_comp, (tm_dsubst_ext _ _ (dscons (dsubst s' x) (dcomp s' s))) by (intros [| n]; reflexivity).
    refine (gs1_ext _ _ _ T0 _ (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_comp _ _ _ Rt) _))).
    apply comp_eq_shift_seq; [exact Rt | intros [| n]; reflexivity].
Qed.

End Stuck.

(** * Examples *)

(** [base], glued at the circle at every stage, is glued there. *)
Example gl_s1_base l rho delta : gl l TS1 rho delta [] TS1 tbase (fun _ _ => RNf tbase).
Proof.
  apply gl_s1_of; [apply C_nil | exact creg_vbase |].
  intros sigma; apply (gs1_nf _ _ _ tbase); [exact (crnf_vbase sigma) | exact I |].
  apply nf_base, Typing.E_refl, T_base, C_nil.
Qed.
