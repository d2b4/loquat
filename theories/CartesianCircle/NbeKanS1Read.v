(** One composition at the circle in C3's completeness model, on
    computations: at each stage it reads its base along a trivial
    direction, its tube at the target where its cofibration holds, and
    otherwise a stuck composition whose tube and base are its own at
    every later stage. The tubes and bases of a stuck composition are
    stated in the cofinal order at every stage (NbeS1Order.v's
    [cle1]), both ways, along which [cs1] moves; the composition itself
    is not, since a later stage can make its direction trivial, and is
    related by gluing (NbeGlueS1.v's [cs1_glue]) to its base or tube,
    which gives the coherence that [cs1_hcom] asks ([s1_coh]).

    Source: Written here, for the circle's clause [cs1] of NbePerS1.v,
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

(** * The cofinal order, both ways *)

(** At the stage [dvar], where a composition is read stage by stage. *)
Definition c0cof (c d : comp) : Prop := c0le c d /\ c0le d c.

(** At every stage, along which [cs1] moves; a tube and a base, being
    values, are read so at every stage. *)
Definition c1cof (c d : comp) : Prop := cle1 c d /\ cle1 d c.

Lemma c1cof_sym c d : c1cof c d -> c1cof d c.
Proof. intros (L1 & L2); split; assumption. Qed.

Lemma c1cof_comp_eq c d : comp_eq c d -> c1cof c d.
Proof. intros H; split; intros m sigma; exists m; apply (H m sigma). Qed.

Lemma cs1_move c c' d d' : cmono d -> cmono d' -> c1cof c d -> c1cof c' d' -> cs1 c c' -> cs1 d d'.
Proof. intros M M' (L & _) (L' & _) S; exact (cs1_cle0 _ _ S _ _ M M' L L'). Qed.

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

(** Two computations related at the circle are related by [cs1] at
    the stage [dvar]. *)
Lemma cper_s1_cs1 rho delta c c' : cper TS1 rho delta c c' -> cs1 c c'.
Proof. intros (_ & _ & H); exact (H dvar). Qed.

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

(** * Coherence of one composition *)

Lemma c0cof_shift2 c0 k sigma x : creg c0 -> c0cof (comp_shift (dcomp k sigma) c0) x ->
  c0cof (comp_shift k (comp_shift sigma c0)) x.
Proof.
  intros R (L1 & L2).
  assert (Q : seq (dcomp (dcomp dvar k) sigma) (dcomp dvar (dcomp k sigma)))
    by (eapply seq_trans; [apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]
                          | apply seq_sym, dcomp_id_l]).
  split; intros m; [destruct (L1 m) as (m' & V) | destruct (L2 m) as (m' & V)]; exists m';
    eapply rle_trans; try exact V;
    [exact (creg_rle c0 m _ _ R Q) | exact (creg_rle c0 m' _ _ R (seq_sym _ _ Q))].
Qed.

(** Given the tube and base related to themselves, and the tube at the
    source to the base, the composition is related to its base at each
    stage along a trivial direction, to its tube at the target at each
    stage where its cofibration holds, and is coherent elsewhere, by
    gluing (NbeGlueS1.v): at each later stage it is still its base, or
    its tube, or its base again. *)
Section Coherent.

Hypotheses
  (HB : forall k, cs1 (comp_shift k cb) (comp_shift k cb))
  (HT : forall k x, Semantics.sat (dcomp k delta) a ->
     cs1 (ctube t rho delta k x) (ctube t rho delta k x))
  (HTB : forall k, Semantics.sat (dcomp k delta) a ->
     cs1 (ctube t rho delta k (dsubst (dcomp k delta) r)) (comp_shift k cb)).

Let Rc : creg c := creg_eval _ _ _ G.
Let Rb : creg cb := creg_eval _ _ _ G.

Let Rt k x : creg (ctube t rho delta k x).
Proof. apply creg_eval, cereg_shift, G. Qed.

Let HBs k sigma : cs1 (comp_shift (dcomp k sigma) cb) (comp_shift k (comp_shift sigma cb)).
Proof.
  exact (cs1_comp_eq _ _ _ _ (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rb)) (HB _)).
Qed.

Lemma s1_rel_refl sigma : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  cs1 (comp_shift sigma c) (comp_shift sigma cb).
Proof.
  intros E; apply (cs1_glue _ _ (HB sigma) (creg_shift _ _ Rb) (proj1 (creg_shift _ _ Rb)) _
    (creg_shift _ _ Rc)).
  intros k; exists (comp_shift (dcomp k sigma) cb); split; [apply HBs |].
  apply (c0cof_agree _ _ _ (creg_shift _ _ Rc)), (c0cof_shift2 _ _ _ _ Rc).
  assert (Ek : dsubst (dcomp (dcomp k sigma) delta) r = dsubst (dcomp (dcomp k sigma) delta) r')
    by (rewrite !dsubst_dcomp2, E; reflexivity).
  exact (s1_cof_refl _ Ek).
Qed.

Lemma s1_rel_tube sigma : Semantics.sat (dcomp sigma delta) a ->
  cs1 (comp_shift sigma c) (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')).
Proof.
  intros Ha; apply (cs1_glue _ _ (HT sigma _ Ha) (Rt _ _) (proj1 (Rt _ _)) _ (creg_shift _ _ Rc)).
  intros k.
  assert (Hk : Semantics.sat (dcomp (dcomp k sigma) delta) a)
    by (apply (sat_ext _ _ _ (seq_sym _ _ (dcomp_assoc _ _ _))), sat_mono, Ha).
  assert (Ek : dsubst k (dsubst (dcomp sigma delta) r') = dsubst (dcomp (dcomp k sigma) delta) r')
    by (symmetry; apply dsubst_dcomp2).
  pose proof (comp_eq_sym _ _ (ctube_shift k sigma (dsubst (dcomp sigma delta) r'))) as Ct.
  rewrite Ek in Ct.
  destruct (stage_cases r r' a (dcomp (dcomp k sigma) delta)) as [E | [(E & _) | (_ & Ha')]];
    [| | contradiction].
  - exists (comp_shift (dcomp k sigma) cb); split.
    + apply (cs1_comp_eq _ _ _ _ (comp_eq_refl _) Ct); rewrite <- E; apply cs1_sym, HTB, Hk.
    + apply (c0cof_agree _ _ _ (creg_shift _ _ Rc)), (c0cof_shift2 _ _ _ _ Rc), (s1_cof_refl _ E).
  - exists (ctube t rho delta (dcomp k sigma) (dsubst (dcomp (dcomp k sigma) delta) r')); split.
    + exact (cs1_comp_eq _ _ _ _ (comp_eq_refl _) Ct (HT _ _ Hk)).
    + apply (c0cof_agree _ _ _ (creg_shift _ _ Rc)), (c0cof_shift2 _ _ _ _ Rc), (s1_cof_tube _ E Hk).
Qed.

(** Off a trivial direction and the cofibration, the composition is
    coherent: at each later stage it is related to what it is there,
    through its base, its tube or the stuck composition at that stage. *)
Lemma s1_coh sigma : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  (forall d d', s1coh (comp_shift sigma c) (dsubst (dcomp sigma delta) r)
     (dsubst (dcomp sigma delta) r') (csubst (dcomp sigma delta) a) d d' -> cs1 d d') /\
  s1stuck (comp_shift sigma c) (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a).
Proof.
  intros Er Ea.
  pose proof (fun s => comp_eq_csim _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s sigma c Rc))) as Cs.
  assert (Ers : forall s, dsubst s (dsubst (dcomp sigma delta) r) <> dsubst s (dsubst (dcomp sigma delta) r') ->
                dsubst (dcomp (dcomp s sigma) delta) r <> dsubst (dcomp (dcomp s sigma) delta) r')
    by (intros s; rewrite !dsubst_dcomp2; exact (fun H => H)).
  assert (Eas : forall s, ~ Semantics.sat s (csubst (dcomp sigma delta) a) ->
                ~ Semantics.sat (dcomp (dcomp s sigma) delta) a)
    by (intros s; rewrite sat_csubst_dcomp; exact (fun H => H)).
  assert (Sat2 : forall s s', Semantics.sat s' (csubst s (csubst (dcomp sigma delta) a)) ->
                 Semantics.sat (dcomp (dcomp s' (dcomp s sigma)) delta) a).
  { intros s s' H; rewrite Semantics.sat_csubst, sat_csubst_dcomp in H.
    refine (proj1 (sat_ext _ _ _ _) H); intros n; unfold dcomp; destruct (delta n); cbn;
      rewrite ?dsubst_comp; reflexivity. }
  assert (Ct : forall s1 s2 x, seq s1 s2 -> comp_eq (ctube t rho delta s1 x) (ctube t rho delta s2 x))
    by (intros s1 s2 x Q m s0; apply rrel_req, (ctube_seq _ _ _ _ _ _ m G Q s0 s0 (seq_refl _))).
  assert (Cb : forall s1 s2, seq s1 s2 -> comp_eq (comp_shift s1 cb) (comp_shift s2 cb))
    by (intros s1 s2 Q m s0; apply rrel_req, (proj2 Rb m), dcomp_seq; [apply seq_refl | exact Q]).
  pose proof (proj1 (creg_shift sigma _ Rc)) as Mc.
  pose proof (cmono_tube_base _ Mc) as (MT & MB).
  split.
  - intros d d' K; destruct K as [s E | s E Hs | s s' x E Hs Hs' | s s' E Hs].
    + assert (Ek : dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r')
        by (rewrite !dsubst_dcomp2; exact E).
      apply (cs1_sim_r _ _ (cs1_move _ _ _ _ (proj1 (creg_shift _ _ Rc)) (cmono_shift _ _ MB)
               (c1cof_comp_eq _ _ (comp_eq_refl _)) (c1cof_sym _ _ (s1_c1_hbase _ Er Ea s))
               (s1_rel_refl _ Ek)) _ _ (Cs s) (csim_refl _)).
    + pose proof (s1_rel_tube _ (proj1 (sat_csubst_dcomp _ _ _ _) Hs)) as D.
      rewrite dsubst_dcomp2 in D.
      exact (cs1_sim_r _ _ (cs1_move _ _ _ _ (proj1 (creg_shift _ _ Rc)) (cmono_shift _ _ MT)
               (c1cof_comp_eq _ _ (comp_eq_refl _)) (c1cof_sym _ _ (s1_c1_htube _ Er Ea s _)) D)
               _ _ (Cs s) (csim_refl _)).
    + pose proof (s1_c1_htube _ (Ers s E) (Eas s Hs) s' x) as T1.
      pose proof (s1_c1_htube _ Er Ea (dcomp s' s) x) as T2.
      pose proof (cs1_comp_eq _ _ _ _ (comp_eq_refl _) (Ct _ _ x (seq_sym _ _ (dcomp_assoc s' s sigma)))
                    (HT _ x (Sat2 s s' Hs'))) as H0.
      refine (cs1_sim_r _ _ (cs1_move _ _ _ _ _ (cmono_shift _ _ MT) (c1cof_sym _ _ T1)
                (c1cof_sym _ _ T2) H0) _ _ _ (csim_refl _)).
      * apply cmono_shift, (cmono_tube_base _ (proj1 (creg_shift _ _ Rc))).
      * apply csim_shift, (csim_tube_base _ _ (Cs s)).
    + pose proof (s1_c1_hbase _ (Ers s E) (Eas s Hs) s') as B1.
      pose proof (s1_c1_hbase _ Er Ea (dcomp s' s)) as B2.
      pose proof (cs1_comp_eq _ _ _ _ (comp_eq_refl _) (Cb _ _ (seq_sym _ _ (dcomp_assoc s' s sigma)))
                    (HB (dcomp s' (dcomp s sigma)))) as H0.
      refine (cs1_sim_r _ _ (cs1_move _ _ _ _ _ (cmono_shift _ _ MB) (c1cof_sym _ _ B1)
                (c1cof_sym _ _ B2) H0) _ _ _ (csim_refl _)).
      * apply cmono_shift, (cmono_tube_base _ (proj1 (creg_shift _ _ Rc))).
      * apply csim_shift, (csim_tube_base _ _ (Cs s)).
  - intros s E Hs; exists (csubst (dcomp (dcomp s sigma) delta) a); split.
    + pose proof (s1_chcom _ (Ers s E) (Eas s Hs)) as H; rewrite !dsubst_dcomp2 in H.
      exact (proj1 (chcom_sim _ _ _ _ _ (Cs s)) H).
    + intros s'; rewrite !Semantics.sat_csubst; apply sat_ext; intros n; unfold dcomp;
        destruct (delta n); cbn; rewrite ?dsubst_comp; reflexivity.
Qed.

End Coherent.

End OneSide.
