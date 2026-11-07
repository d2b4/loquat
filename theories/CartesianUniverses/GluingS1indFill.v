(** The stuck composition at the circle that [s1ind] reads, in C4's gluing family (Gluing.v): a
    term glued and tied to a stuck composition [X] (GluingS1Stuck.v) has the premises of the Kan
    predicate at the circle ([gcom_prem_s1]) in the environment where [s1ind_comt] reads [X]'s
    base and tube ([cs1env], NbeHcomS1ind.v), and so the filler of its parts is glued and tied at
    every point of its line ([gl_fill_s1], [gtie_fill_s1]), as GluingFillAt.v gives. Part
    (n4d7b3b1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after C3's GluingS1indFill.v ([glued_fill_s1], CartesianCircle), whose
    filler is glued by its composition rule at the circle; here the filler is read from the
    premises, which hold ties too.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingS1Stuck GluingFillAt NbeFillS1.
From Loquat.CartesianUniverses Require Import GluingKanLeaves NbeSemComplete NbeSemS1 NbeKanS1Read GluingS1Rules
  NbeSbS1 Presupposition.
Import ListNotations.

Section Fill.

Variables (Delta : list ty) (u : tm) (X wb wl : comp) (rho : cenv) (r r' : dim) (a : cof) (t b : tm)
  (l : nat).
Hypotheses (HD : wf_ctx [] Delta) (G : cereg rho) (RX : creg X) (Rb : creg wb) (Rl : creg wl)
  (Hc : chcom X r r' a) (Y : gtie Delta TS1 u X)
  (Ha : decide [] a = false) (Hu : tm_eq [] Delta u (com TS1 r r' a t b) TS1)
  (HK : kan_ok [] Delta TS1 r r' a t b)
  (Ht : forall theta, decide [] (csubst theta (cshift a)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X)))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X))).

Local Notation env := (cs1env X wb wl rho).
Local Notation tube := (papp (var 1) (dvar 0)).

Let E : cereg env.
Proof. apply cereg_cs1env; assumption. Qed.

Let Rt := proj1 (creg_tube_base _ RX).
Let Ru := proj2 (creg_tube_base _ RX).

(** The reading related to itself, by its tie at the identity stage. *)
Lemma stuck_self : s1parts X r a (chtube X) (chbase X) a.
Proof.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GD.
  destruct (proj1 (cper_s1_iff _ _ _ _ GD) (gtie_id _ _ _ _ HD RX Y)) as (_ & _ & S).
  pose proof (S dvar) as S0.
  exact (s1parts_s1per _ _ _ _ _ _ (s1per_trans _ _ _ (s1per_sym _ _ S0) S0) Hc Hc).
Qed.

(** The premises of the Kan predicate at the circle, the reading's tube and base read from the
    environment of [s1ind_comt]. *)
Theorem gcom_prem_s1 : gcom_prem l TS1 env dvar Delta TS1 r r' a t b tube (var 0).
Proof.
  destruct stuck_self as (_ & Tt & Tb & _).
  assert (Q : forall sigma x, ccof (ctube tube env dvar sigma x) (comp_shift (dscons x sigma) (chtube X)))
    by (intros sigma x; exact (ccof_tube_cs1envp (chtube X) (chbase X) wb wl rho sigma x Rt Ru Rb Rl G)).
  assert (RT : forall sigma x, creg (ctube tube env dvar sigma x)) by (intros sigma x; apply creg_eval, cereg_shift, E).
  assert (QB : ccof (ceval (var 0) env dvar) (chbase X)) by exact (ccof_var 0 env dvar E).
  assert (RB : creg (ceval (var 0) env dvar)) by (apply creg_eval, E).
  constructor.
  - intros sigma x; eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
    exact (tyof_s1_self _ _ _ (wf_ctx_dsubst sigma _ HD)).
  - rewrite !dsubst_id, csubst_id; exact HK.
  - intros sigma x Hs.
    assert (Hd : decide [] (csubst (dscons x sigma) (cshift a)) = true)
      by (apply (proj2 (decide_csubst _ _)), (proj2 (Semantics.sat_cshift _ _)); exact Hs).
    pose proof (Ht _ Hd) as T0; rewrite dctx_dscons_dshift in T0.
    assert (T1 : gs1 (dctx sigma Delta) (tm_dsubst (dscons x sigma) t) (ctube tube env dvar sigma x)).
    { refine (gs1_per _ _ _ (creg_shift _ _ Rt) (RT sigma x) _ _ T0).
      exact (s1per_move _ _ _ _ (creg_mono _ (creg_shift _ _ Rt)) (creg_mono _ (RT sigma x))
        (c1cof_comp_eq _ _ (comp_eq_refl _)) (ccof_c1cof _ _ (ccof_sym _ _ (Q sigma x))) (Tt _ _ Hs)). }
    eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
    split; [| exact T1].
    split; [exact (RT sigma x) | split; [exact (gs1_typed _ _ _ T1) | exact (tyof_s1_self _ _ _ (wf_ctx_dsubst sigma _ HD))]].
  - intros sigma x Hs.
    exact (gtie_ccof _ _ _ _ _ (RT sigma x) (ccof_sym _ _ (Q sigma x))
      (gtie_stuck_tube _ _ _ _ _ _ HD RX Hc Y _ _ Ha Hu HK sigma x Hs)).
  - intros sigma.
    assert (T1 : gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (ceval (var 0) env dvar))).
    { refine (gs1_per _ _ _ (creg_shift _ _ Ru) (creg_shift _ _ RB) _ _ (Hb sigma)).
      exact (s1per_move _ _ _ _ (creg_mono _ (creg_shift _ _ Ru)) (creg_mono _ (creg_shift _ _ RB))
        (c1cof_comp_eq _ _ (comp_eq_refl _)) (ccof_c1cof _ _ (ccof_shift _ _ _ (ccof_sym _ _ QB))) (Tb sigma)). }
    eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
    split; [| exact T1].
    split; [exact (creg_shift _ _ RB) | split; [exact (gs1_typed _ _ _ T1) | exact (tyof_s1_self _ _ _ (wf_ctx_dsubst sigma _ HD))]].
  - exact (gtie_ccof _ _ _ _ _ RB (ccof_sym _ _ QB) (gtie_stuck_base _ _ _ _ _ _ HD RX Hc Y _ _ Ha Hu HK)).
  - split; [reflexivity | split; [reflexivity | split; [intros s; reflexivity | split]]].
    + intros s x; exact (cteq_s1 _ _ _ _ _).
    + split; [exact (fill_s1_base X wb wl (chtube X) (chbase X) wb wl rho rho r a a G G RX Rt Ru Rb Rb Rl Rl stuck_self) |].
      split; [exact (fill_s1_tube X wb wl (chtube X) (chbase X) wb wl rho rho r a a G G RX Rt Ru Rb Rb Rl Rl stuck_self) |].
      exact (fill_s1_tube_base X wb wl (chtube X) (chbase X) rho r a a G RX Rb Rl stuck_self).
  - intros tau xi D _ _; exists 0; exact (cteq_s1 _ _ _ _ _).
Qed.

Local Notation F := (fill TS1 r a tube (var 0)).

(** The filler of the term's parts, glued at a point to the filler's value there. *)
Theorem gl_fill_s1 x :
  gl_one l TS1 env (dscons x dvar) Delta TS1 (tm_dsubst1 x (fill TS1 r a t b)) (ceval F env (dscons x dvar)).
Proof.
  pose proof (gl_fill_at l TS1 env dvar Delta TS1 r r' a t b tube (var 0) x E gcom_prem_s1
    (fun s => gkan_s1 _ _ _ (cereg_shift _ _ (cereg_shift _ _ E)))) as P.
  rewrite dsubst_id, csubst_id in P; apply P.
  exact (proj1 (fill_s1 X wb wl (chtube X) (chbase X) wb wl rho rho r a a G G RX Rt Ru Rb Rb Rl Rl stuck_self dvar x)).
Qed.

(** And tied to it. *)
Theorem gtie_fill_s1 x : gtie Delta TS1 (tm_dsubst1 x (fill TS1 r a t b)) (ceval F env (dscons x dvar)).
Proof.
  pose proof (gtie_fill_at l TS1 env dvar Delta TS1 r r' a t b tube (var 0) x E gcom_prem_s1) as P.
  rewrite dsubst_id, csubst_id in P; exact P.
Qed.

End Fill.

(** * Examples *)

(** The tube that the filler reads from [s1ind_comt]'s environment is the reading's tube. *)
Example ccof_tube_cs1env X wb wl rho sigma x : creg X -> creg wb -> creg wl -> cereg rho ->
  ccof (ctube (papp (var 1) (dvar 0)) (cs1env X wb wl rho) dvar sigma x) (comp_shift (dscons x sigma) (chtube X)).
Proof.
  intros RX Rb Rl G.
  exact (ccof_tube_cs1envp _ _ _ _ _ _ _ (proj1 (creg_tube_base _ RX)) (proj2 (creg_tube_base _ RX)) Rb Rl G).
Qed.
