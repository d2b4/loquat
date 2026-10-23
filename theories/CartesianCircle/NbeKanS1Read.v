(** One composition at the circle in C3's completeness model, on
    computations: at each stage it reads its base along a trivial
    direction, its tube at the target where its cofibration holds, and
    otherwise a stuck composition whose tube and base are its own at
    every later stage. [cs1] reads only the stage [dvar], so each
    reading is stated in the cofinal order at that stage
    (NbeS1Order.v), both ways, along which [cs1] moves.

    Source: Written here, for the circle's clause [cs1] of NbePer.v,
    following C3's NbeComRead.v, whose readings at [bool] of one
    composition it restates at the circle; C2's files have no circle.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKan, CartesianInterval.Semantics,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision.
From Loquat.CartesianCircle Require Export NbeKan.
Import ListNotations.

(** * The cofinal order at the stage [dvar], both ways *)

Definition c0cof (c d : comp) : Prop := c0le c d /\ c0le d c.

Lemma c0cof_sym c d : c0cof c d -> c0cof d c.
Proof. intros (L1 & L2); split; assumption. Qed.

Lemma creg_c0mono c : creg c -> c0mono c.
Proof. intros (M & _) m m' H; apply (M _ _ H). Qed.

Lemma c0cof_refl c : c0cof c c.
Proof. split; intros m; exists m; apply rle_refl. Qed.

(** [cs1] moves along the order both ways to monotone computations. *)
Lemma cs1_move c c' d d' : c0mono d -> c0mono d' -> c0cof c d -> c0cof c' d' ->
  cs1 c c' -> cs1 d d'.
Proof. intros M M' (L & _) (L' & _) S; exact (cs1_cle0 _ _ S _ _ M M' L L'). Qed.

Lemma c0cof_seq c sigma sigma' : creg c -> seq sigma sigma' ->
  c0cof (comp_shift sigma c) (comp_shift sigma' c).
Proof.
  intros R E; split; intros m; exists m; cbv [comp_shift vshift]; apply creg_rle; try exact R;
    apply dcomp_seq; first [apply seq_refl | exact E | apply seq_sym, E].
Qed.

Lemma c0cof_shift_id c : creg c -> c0cof (comp_shift dvar c) c.
Proof.
  intros R; split; intros m; exists m; cbv [comp_shift vshift]; apply creg_rle; try exact R;
    [apply dcomp_id_l | apply seq_sym, dcomp_id_l].
Qed.

(** A computation read between another at one fuel and the next. *)
Lemma c0cof_succ c d : c 0 dvar = RBot ->
  (forall n, rle (d n dvar) (c (S n) dvar)) -> (forall n, rle (c (S n) dvar) (d (S n) dvar)) ->
  c0cof c d.
Proof.
  intros E0 L1 L2; split; intros m.
  - destruct m as [| n]; [exists 0; rewrite E0; exact I | exists (S n); apply L2].
  - exists (S m); apply L1.
Qed.

(** Two computations related at the circle are related by [cs1] at
    the stage [dvar]. *)
Lemma cper_s1_cs1 rho delta c c' : cper TS1 rho delta c c' -> cs1 c c'.
Proof.
  intros (R & R' & H).
  exact (cs1_move _ _ _ _ (creg_c0mono _ R) (creg_c0mono _ R')
           (c0cof_shift_id _ R) (c0cof_shift_id _ R') (H dvar)).
Qed.

(** * Composition at the circle at one fuel *)

Lemma eval_com_s1 n r r' a t b rho delta sigma :
  eval (S n) (com TS1 r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else RHcom (dsubst d r) (dsubst d r') (csubst d a) T (vshift sigma (eval n b rho delta)).
Proof. reflexivity. Qed.

Lemma seq_trans s1 s2 s3 : seq s1 s2 -> seq s2 s3 -> seq s1 s3.
Proof. intros H H' n; rewrite H; apply H'. Qed.

(** The stage [σ] and the stage [dvar] after it agree on the outer
    dimensions. *)
Lemma seq_dcomp_id delta sigma : seq (dcomp (dcomp dvar sigma) delta) (dcomp sigma delta).
Proof. apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]. Qed.

Lemma sat_csubst_dcomp a delta sigma s :
  Semantics.sat s (csubst (dcomp sigma delta) a) <-> Semantics.sat (dcomp (dcomp s sigma) delta) a.
Proof.
  rewrite sat_csubst; apply sat_ext; intros n; symmetry; apply dsubst_dcomp.
Qed.

Lemma dsubst_dcomp2 s sigma delta r :
  dsubst (dcomp (dcomp s sigma) delta) r = dsubst s (dsubst (dcomp sigma delta) r).
Proof. rewrite !dsubst_dcomp; reflexivity. Qed.

(** * One composition *)

Section OneSide.

Variables (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage).
Hypothesis (G : cereg rho).

Local Notation c := (ceval (com TS1 r r' a t b) rho delta).
Local Notation cb := (ceval b rho delta).

Lemma s1_at_refl sigma n : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  c (S n) sigma = eval n b (cat rho (S n)) delta sigma.
Proof.
  intros E; unfold ceval; rewrite eval_com_s1; cbv zeta.
  rewrite E, (proj2 (dim_eqb_spec _ _) eq_refl); reflexivity.
Qed.

Lemma s1_at_tube sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
                    (dscons (dsubst (dcomp sigma delta) r') dvar).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_s1; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  rewrite (proj2 (InstanceLaws.decide_csubst _ _) Ea); reflexivity.
Qed.

Lemma s1_at_stuck sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = RHcom (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a)
    (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
    (vshift sigma (eval n b (cat rho (S n)) delta)).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_s1; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  destruct (decide [] _) eqn:D; [apply InstanceLaws.decide_csubst in D; contradiction |].
  reflexivity.
Qed.

(** A tube read inside a composition at one fuel, at a stage [k], is
    the tube at [k 0] and a stage equal to [k]'s tail after [σ]. *)
Lemma s1_tube_c0cof sigma k sigma1 x : seq (dcomp (fun i => k (S i)) sigma) sigma1 -> k 0 = x ->
  forall d, d 0 dvar = RBot ->
  (forall n, d (S n) dvar =
     eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)) k) ->
  c0cof d (ctube t rho delta sigma1 x).
Proof.
  intros Q Ek d E0 Ed; apply c0cof_succ; [exact E0 | intros n | intros n]; rewrite Ed;
    destruct (com_tube_le n t rho delta sigma k G) as (L1 & L2); rewrite Ek in L1, L2.
  - eapply rle_trans; [| exact L1].
    apply (rrel_req _ _ (ctube_seq _ _ _ _ _ _ _ G (seq_sym _ _ Q) dvar dvar (seq_refl _))).
  - eapply rle_trans; [exact L2 |].
    apply (rrel_req _ _ (ctube_seq _ _ _ _ _ _ _ G Q dvar dvar (seq_refl _))).
Qed.

(** Along a trivial direction, the composition is its base. *)
Lemma s1_cof_refl sigma : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  c0cof (comp_shift sigma c) (comp_shift sigma cb).
Proof.
  intros E; pose proof (seq_dcomp_id delta sigma) as Q.
  assert (E0 : dsubst (dcomp (dcomp dvar sigma) delta) r = dsubst (dcomp (dcomp dvar sigma) delta) r')
    by (rewrite !(dsubst_seq _ _ _ Q); exact E).
  apply c0cof_succ; [reflexivity | intros n | intros n]; cbv [comp_shift vshift];
    rewrite (s1_at_refl _ _ E0); unfold ceval; apply eval_le; try lia.
  - apply cat_le; [exact G | lia].
  - apply env_le_refl.
Qed.

(** Where the cofibration holds off a trivial direction, it is its tube
    at the target. *)
Lemma s1_cof_tube sigma : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  c0cof (comp_shift sigma c) (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')).
Proof.
  intros Er Ea; pose proof (seq_dcomp_id delta sigma) as Q.
  assert (Er0 : dsubst (dcomp (dcomp dvar sigma) delta) r <> dsubst (dcomp (dcomp dvar sigma) delta) r')
    by (rewrite !(dsubst_seq _ _ _ Q); exact Er).
  assert (Ea0 : Semantics.sat (dcomp (dcomp dvar sigma) delta) a) by (apply (sat_ext _ _ _ Q), Ea).
  apply (s1_tube_c0cof (dcomp dvar sigma) (dscons (dsubst (dcomp (dcomp dvar sigma) delta) r') dvar));
    [| apply dsubst_seq, Q | reflexivity |].
  - apply (seq_trans _ (dcomp dvar (dcomp dvar sigma))); [apply dcomp_seq; intros i; reflexivity |].
    apply (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)).
  - intros n; cbv [comp_shift vshift]; exact (s1_at_tube _ _ Er0 Ea0).
Qed.

(** Off the cofibration and a trivial direction, it is a stuck
    composition, whose tube and base are the composition's, at every
    stage after it. *)
Section Stuck.

Variable sigma : stage.
Hypotheses (Er : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r')
  (Ea : ~ Semantics.sat (dcomp sigma delta) a).

Let Q := seq_dcomp_id delta sigma.

Let Er0 : dsubst (dcomp (dcomp dvar sigma) delta) r <> dsubst (dcomp (dcomp dvar sigma) delta) r'.
Proof. rewrite !(dsubst_seq _ _ _ Q); exact Er. Qed.

Let Ea0 : ~ Semantics.sat (dcomp (dcomp dvar sigma) delta) a.
Proof. rewrite (sat_ext _ _ _ Q); exact Ea. Qed.

Lemma s1_chcom : chcom (comp_shift sigma c) (dsubst (dcomp sigma delta) r)
  (dsubst (dcomp sigma delta) r') (csubst (dcomp sigma delta) a).
Proof.
  exists 1; intros [| n] Hm; [lia |]; cbv [comp_shift vshift]; rewrite (s1_at_stuck _ _ Er0 Ea0).
  rewrite !(dsubst_seq _ _ _ Q), (csubst_ext _ _ a Q); eauto.
Qed.

Lemma s1_cof_htube s x :
  c0cof (comp_shift (dscons x s) (chtube (comp_shift sigma c))) (ctube t rho delta (dcomp s sigma) x).
Proof.
  apply (s1_tube_c0cof (dcomp dvar sigma) (dcomp dvar (dscons x s))); [| apply dsubst_id | reflexivity |].
  - apply (seq_trans _ (dcomp s (dcomp dvar sigma))); [apply dcomp_seq; [apply dcomp_id_l | apply seq_refl] |].
    apply dcomp_seq; [apply seq_refl | apply dcomp_id_l].
  - intros n; cbv [comp_shift vshift chtube]; rewrite (s1_at_stuck _ _ Er0 Ea0); reflexivity.
Qed.

Lemma s1_cof_hbase s :
  c0cof (comp_shift s (chbase (comp_shift sigma c))) (comp_shift (dcomp s sigma) cb).
Proof.
  assert (Q2 : seq (dcomp (dcomp dvar s) (dcomp dvar sigma)) (dcomp dvar (dcomp s sigma))).
  { apply (seq_trans _ (dcomp s sigma)); [| apply seq_sym, dcomp_id_l].
    apply (seq_trans _ (dcomp s (dcomp dvar sigma))); [apply dcomp_seq; [apply dcomp_id_l | apply seq_refl] |].
    apply dcomp_seq; [apply seq_refl | apply dcomp_id_l]. }
  pose proof (creg_eval b rho delta G) as R.
  apply c0cof_succ; [reflexivity | intros n | intros n]; cbv [comp_shift vshift chbase];
    rewrite (s1_at_stuck _ _ Er0 Ea0); cbv [vshift].
  - eapply rle_trans; [apply (creg_rle _ _ _ _ R (seq_sym _ _ Q2)) |].
    unfold ceval; apply eval_le; [lia | apply cat_le; [exact G | lia]].
  - eapply rle_trans; [| apply (creg_rle _ _ _ _ R Q2)].
    unfold ceval; apply eval_le; [lia | apply env_le_refl].
Qed.

End Stuck.

End OneSide.
