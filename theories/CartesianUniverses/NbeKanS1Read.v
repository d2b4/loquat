(** One composition at the circle in C4's completeness model (C4's
    Norm, part (n3d8g4), docs/plans/c4-norm.md), on computations: at
    each stage it reads its base along a trivial direction, its tube at
    the target where its cofibration holds, and otherwise a stuck
    composition whose tube and base are its own at every later stage.
    The tubes and bases of a stuck composition are stated in the
    cofinal order at every stage (NbeCofS1.v's [cle1]), both ways,
    along which [s1per] moves; the composition itself is not, since a
    later stage can make its direction trivial, and is related by
    gluing to its base or tube in NbeKanS1Coh.v.

    Source: Written here, following C3's NbeKanS1Read.v
    (CartesianCircle), unchanged but for its imports and C4's names:
    C3's [cs1] is [s1per] (NbePerS1.v), and C3's [cs1_cle0] is
    NbeCofS1.v's [s1per_cle0]. Two computations related at the circle
    are related by [s1per] through NbeSemS1.v's [cper_s1_iff], which
    asks the environment regular, since C4's relation at a type depends
    on its environment. C3's file restates at the circle C3's
    NbeComRead.v, whose readings at [bool] of one composition it
    follows.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKan, CartesianUniverses.NbeCofS1,
    CartesianUniverses.NbeS1Agree, CartesianUniverses.NbeSemS1,
    CartesianUniverses.NbeBeta,
    CartesianInterval.Semantics, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKan.
From Loquat.CartesianUniverses Require Export NbeCofS1 NbeS1Agree.
From Loquat.CartesianUniverses Require Import NbeSemS1 NbeBeta.
Import ListNotations.

(** * The cofinal order, both ways *)

(** At the stage [dvar], where a composition is read stage by stage. *)
Definition c0cof (c d : comp) : Prop := c0le c d /\ c0le d c.

(** At every stage, along which [s1per] moves; a tube and a base, being
    values, are read so at every stage. *)
Definition c1cof (c d : comp) : Prop := cle1 c d /\ cle1 d c.

Lemma c1cof_sym c d : c1cof c d -> c1cof d c.
Proof. intros (L1 & L2); split; assumption. Qed.

Lemma c1cof_comp_eq c d : comp_eq c d -> c1cof c d.
Proof. intros H; split; intros m sigma; exists m; apply (H m sigma). Qed.

Lemma ccof_c1cof c d : ccof c d -> c1cof c d.
Proof.
  intros (L & U); split; intros m sigma;
    [destruct (L m) as (m' & V) | destruct (U m) as (m' & V)]; exists m'; apply V.
Qed.

Lemma c1cof_trans c d e : c1cof c d -> c1cof d e -> c1cof c e.
Proof.
  intros (L1 & U1) (L2 & U2); split; intros m sigma;
    [destruct (L1 m sigma) as (m1 & V1); destruct (L2 m1 sigma) as (m2 & V2)
    | destruct (U2 m sigma) as (m1 & V1); destruct (U1 m1 sigma) as (m2 & V2)];
    exists m2; eapply rle_trans; eassumption.
Qed.

Lemma s1per_move c c' d d' : cmono d -> cmono d' -> c1cof c d -> c1cof c' d' -> s1per c c' -> s1per d d'.
Proof. intros M M' (L & _) (L' & _) S; exact (s1per_cle0 _ _ S _ _ M M' L L'). Qed.

(** A computation read between another at one fuel and the next. *)
Lemma c0cof_succ c d : c 0 dvar = RBot ->
  (forall n, rle (d n dvar) (c (S n) dvar)) -> (forall n, rle (c (S n) dvar) (d (S n) dvar)) ->
  c0cof c d.
Proof.
  intros E0 L1 L2; split; intros m.
  - destruct m as [| n]; [exists 0; rewrite E0; exact I | exists (S n); apply L2].
  - exists (S m); apply L1.
Qed.

Lemma c1cof_succ c d : (forall s, c 0 s = RBot) ->
  (forall n s, rle (d n s) (c (S n) s)) -> (forall n s, rle (c (S n) s) (d (S n) s)) ->
  c1cof c d.
Proof.
  intros E0 L1 L2; split; intros m s.
  - destruct m as [| n]; [exists 0; rewrite E0; exact I | exists (S n); apply L2].
  - exists (S m); apply L1.
Qed.

(** A regular computation cofinal with [x] at the stage [dvar] after
    [s] agrees with it at [s]. *)
Lemma c0cof_agree c s x : creg c -> c0cof (comp_shift s c) x -> cagree1 c s x.
Proof.
  intros R (L1 & L2); left; split; intros m.
  - destruct (L1 m) as (m' & V); exists m'; eapply rle_trans; [| exact V].
    exact (creg_rle c m _ _ R (seq_sym _ _ (dcomp_id_l s))).
  - destruct (L2 m) as (m' & V); exists m'; eapply rle_trans; [exact V |].
    exact (creg_rle c m' _ _ R (dcomp_id_l s)).
Qed.

(** Two computations related at the circle are related by [s1per] at
    the stage [dvar]. *)
Lemma cper_s1_s1per rho delta c c' : cereg rho -> cper TS1 rho delta c c' -> s1per c c'.
Proof. intros G H; apply (cper_s1_iff _ _ _ _ G) in H as (_ & _ & H); exact (H dvar). Qed.

(** * Composition at the circle at one fuel *)

Lemma eval_com_s1 n r r' a t b rho delta sigma :
  eval (S n) (com TS1 r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else RHcom (dsubst d r) (dsubst d r') (csubst d a) T (vshift sigma (eval n b rho delta)).
Proof. reflexivity. Qed.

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

(** The tube at a stage after another is the tube at the composite. *)
Lemma ctube_shift k sigma x :
  comp_eq (comp_shift k (ctube t rho delta sigma x)) (ctube t rho delta (dcomp k sigma) (dsubst k x)).
Proof.
  intros m s; cbv [comp_shift vshift]; apply rrel_req.
  eapply rrel_trans; [apply (ctube_stage t rho delta sigma x (dcomp s k) m G) |].
  eapply rrel_trans; [| apply rrel_sym, (ctube_stage t rho delta (dcomp k sigma) (dsubst k x) s m G)].
  rewrite dsubst_dcomp.
  exact (ctube_seq t rho delta _ _ _ m G (dcomp_assoc s k sigma) dvar dvar (seq_refl _)).
Qed.

(** Off the cofibration and a trivial direction, it is a stuck
    composition, whose tube and base are the composition's, at every
    stage after it, the tube and base being values. *)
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

Lemma s1_c1_htube s x :
  c1cof (comp_shift (dscons x s) (chtube (comp_shift sigma c))) (ctube t rho delta (dcomp s sigma) x).
Proof.
  apply c1cof_succ; [intros k; reflexivity | intros n k | intros n k];
    cbv [comp_shift vshift chtube]; rewrite (s1_at_stuck _ _ Er0 Ea0);
    destruct (com_tube_le n t rho delta (dcomp dvar sigma) (dcomp k (dscons x s)) G) as (L1 & L2);
    pose proof (fun m => rrel_req _ _ (ctube_stage t rho delta (dcomp s sigma) x k m G)) as St;
    assert (Sq : seq (dcomp (fun i => dcomp k (dscons x s) (S i)) (dcomp dvar sigma))
                   (dcomp k (dcomp s sigma)))
      by (intros i; unfold dcomp; cbn [dscons]; rewrite dsubst_id, dsubst_comp; reflexivity);
    pose proof (fun m => rrel_req _ _ (ctube_seq t rho delta _ _ (dsubst k x) m G Sq dvar dvar
                  (seq_refl _))) as Sv.
  - eapply rle_trans; [apply (St n) |]; eapply rle_trans; [| exact L1]; apply (Sv n).
  - eapply rle_trans; [exact L2 |]; eapply rle_trans; [apply (Sv (S n)) | apply (St (S n))].
Qed.

Lemma s1_c1_hbase s :
  c1cof (comp_shift s (chbase (comp_shift sigma c))) (comp_shift (dcomp s sigma) cb).
Proof.
  pose proof (creg_eval b rho delta G) as R.
  apply c1cof_succ; [intros k; reflexivity | intros n k | intros n k];
    cbv [comp_shift vshift chbase]; rewrite (s1_at_stuck _ _ Er0 Ea0); cbv [vshift];
    assert (Q2 : seq (dcomp (dcomp k s) (dcomp dvar sigma)) (dcomp k (dcomp s sigma)))
      by (intros i; unfold dcomp; rewrite dsubst_id, dsubst_comp; reflexivity).
  - eapply rle_trans; [apply (creg_rle _ _ _ _ R (seq_sym _ _ Q2)) |].
    unfold ceval; apply eval_le; [lia | apply cat_le; [exact G | lia]].
  - eapply rle_trans; [| apply (creg_rle _ _ _ _ R Q2)].
    unfold ceval; apply eval_le; [lia | apply env_le_refl].
Qed.

End Stuck.

End OneSide.
