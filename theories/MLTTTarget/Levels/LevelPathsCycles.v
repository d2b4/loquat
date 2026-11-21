(** The rounds of Bellman–Ford with no cycle of negative weight, for
    D5-Lvl (part (l5b1) of docs/plans/d5-levels.md): when [incons E]
    finds no such cycle, every closed walk along [E] weighs at least 0
    ([closed_nonneg]), every walk has one between the same nodes of at
    most [length E] edges that weighs no more ([shorten]), and so the
    weights after [fuel E] rounds meet every edge ([dist_triangle]) and
    put each node at distance 0 from itself ([dist_self]). An
    assignment meeting the edges is built from them.

    Source: Written here, the textbook argument that Bellman–Ford's
    rounds converge without a cycle of negative weight: a walk longer
    than the edges repeats one (Stdlib's [ListDec.not_NoDup]), and
    cutting the cycle that the repetition closes weighs no more.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List ListDec Lia ZArith.
From Loquat.MLTTTarget.Levels Require Import LevelAtoms LevelPaths LevelPathsWalks LevelEntail.

Open Scope Z_scope.

(** * Walks as lists of edges *)

(** [lwalk u v l]: the edges [l], in order, lead from [u] to [v]. *)
Inductive lwalk : node -> node -> list edge -> Prop :=
| lw_nil u : lwalk u u nil
| lw_cons u b v w l : lwalk b v l -> lwalk u v ((u, b, w) :: l).

Example lwalk_two :
  lwalk None (Some 1%nat) ((None, Some 0%nat, 2) :: (Some 0%nat, Some 1%nat, -1) :: nil).
Proof. repeat constructor. Qed.

Fixpoint weight (l : list edge) : Z :=
  match l with nil => 0 | ed :: l => snd ed + weight l end.

Lemma weight_app l1 l2 : weight (l1 ++ l2) = weight l1 + weight l2.
Proof. induction l1 as [| ed l1 IH]; cbn; [reflexivity | rewrite IH; lia]. Qed.

Lemma lwalk_app u x v l1 l2 : lwalk u x l1 -> lwalk x v l2 -> lwalk u v (l1 ++ l2).
Proof. intros H1 H2; induction H1; cbn; [exact H2 | constructor; auto]. Qed.

Lemma lwalk_split u v l1 l2 : lwalk u v (l1 ++ l2) -> exists x, lwalk u x l1 /\ lwalk x v l2.
Proof.
  revert u; induction l1 as [| ed l1 IH]; cbn; intros u H; [exists u; split; [constructor | exact H] |].
  inversion H as [| u' b v' w l H' ]; subst.
  destruct (IH _ H') as (x & H1 & H2); exists x; split; [constructor; exact H1 | exact H2].
Qed.

Lemma lwalk_head u v x y w l : lwalk u v ((x, y, w) :: l) -> u = x.
Proof. inversion 1; reflexivity. Qed.

(** LevelPathsWalks.v's walks, built at their end, against these. *)
Lemma walk_cons E u b v w m z : walk E b v m z -> In (u, b, w) E -> walk E u v (S m) (w + z).
Proof.
  induction 1 as [| a b' w' m z H IH Hin]; intros Hu.
  - replace (w + 0) with (0 + w) by lia; econstructor; [constructor | exact Hu].
  - replace (w + (z + w')) with ((w + z) + w') by lia; econstructor; [exact (IH Hu) | exact Hin].
Qed.

Lemma lwalk_walk E u v l : lwalk u v l -> incl l E -> walk E u v (length l) (weight l).
Proof.
  induction 1 as [u | u b v w l H IH]; intros Hl; [constructor |].
  cbn [length weight snd]; apply (walk_cons E u b);
    [apply IH; intros ed Hed; apply Hl; right; exact Hed | apply Hl; left; reflexivity].
Qed.

Lemma walk_lwalk E u v m z : walk E u v m z ->
  exists l, lwalk u v l /\ incl l E /\ length l = m /\ weight l = z.
Proof.
  induction 1 as [| a b w m z H (l & Hl & Hi & Hm & Hz) Hin].
  - exists nil; repeat split; [constructor | intros ? [] ].
  - exists (l ++ (a, b, w) :: nil); repeat split.
    + apply (lwalk_app _ a); [exact Hl | repeat constructor].
    + intros ed Hed; apply in_app_or in Hed as [Hed | [<- | []]]; [exact (Hi _ Hed) | exact Hin].
    + rewrite length_app; cbn; lia.
    + rewrite weight_app; cbn; lia.
Qed.

(** * Cutting a cycle *)

Lemma edge_eq_dec (x y : edge) : {x = y} + {x <> y}.
Proof. repeat decide equality; apply Z.eq_dec. Qed.

(** A walk of more edges than [E] has repeats one, and splits into a
    closed walk and a shorter walk between its ends. *)
Lemma cut_cycle E u v l : lwalk u v l -> incl l E -> (length E < length l)%nat ->
  exists p c r, lwalk p p c /\ lwalk u v r /\ incl c E /\ incl r E /\
    (length c < length l)%nat /\ (length r < length l)%nat /\ weight l = weight c + weight r.
Proof.
  intros Hl Hi Hlen.
  assert (Hnd : ~ NoDup l) by (intros Hnd; pose proof (NoDup_incl_length Hnd Hi); lia).
  apply (not_NoDup (fun x y => match edge_eq_dec x y with
    left h => or_introl h | right h => or_intror h end)) in Hnd as ([[p q] w] & l1 & l2 & l3 & ->).
  apply lwalk_split in Hl as (y & H1 & H2); pose proof (lwalk_head _ _ _ _ _ _ H2) as <-.
  rewrite app_comm_cons in H2; apply lwalk_split in H2 as (z & H2 & H3).
  pose proof (lwalk_head _ _ _ _ _ _ H3) as <-.
  exists z, ((z, q, w) :: l2), (l1 ++ (z, q, w) :: l3); repeat split.
  - exact H2.
  - exact (lwalk_app _ _ _ _ _ H1 H3).
  - intros ed Hed; apply Hi; apply in_or_app; right; rewrite app_comm_cons; apply in_or_app; left; exact Hed.
  - intros ed Hed; apply Hi; apply in_app_or in Hed as [Hed | Hed]; apply in_or_app; [left; exact Hed | right].
    destruct Hed as [<- | Hed]; [left; reflexivity | right; apply in_or_app; right; right; exact Hed].
  - rewrite length_app; cbn; rewrite length_app; cbn; lia.
  - rewrite !length_app; cbn; rewrite length_app; cbn; lia.
  - rewrite !weight_app; cbn; rewrite weight_app; cbn; lia.
Qed.

(** * No cycle of negative weight *)

(** A closed walk of at most [length E] edges is within the rounds. *)
Lemma closed_short_nonneg E x l : incons E = false -> lwalk x x l -> incl l E ->
  (length l <= length E)%nat -> 0 <= weight l.
Proof.
  intros Hc Hl Hi Hlen; destruct l as [| [[a b] w] l']; [cbn; lia |].
  pose proof (lwalk_head _ _ _ _ _ _ Hl) as ->.
  destruct (dist_complete E (fuel E) _ _ _ _ (lwalk_walk E _ _ _ Hl Hi) ltac:(unfold fuel; lia))
    as (y & Hy & Hyz).
  unfold incons in Hc; rewrite <- Bool.not_true_iff_false, existsb_exists in Hc.
  destruct (Z.ltb_spec y 0) as [Hlt | Hge]; [| lia].
  exfalso; apply Hc; exists a; split; [| rewrite Hy; apply Z.ltb_lt; exact Hlt].
  apply in_flat_map; exists (a, b, w); split; [apply Hi; left; reflexivity | left; reflexivity].
Qed.

Theorem closed_nonneg E x l : incons E = false -> lwalk x x l -> incl l E -> 0 <= weight l.
Proof.
  intros Hc; remember (length l) as n eqn:Hn; revert x l Hn.
  induction n as [n IH] using (well_founded_induction lt_wf); intros x l -> Hl Hi.
  destruct (Nat.le_gt_cases (length l) (length E)) as [Hle | Hgt];
    [exact (closed_short_nonneg E x l Hc Hl Hi Hle) |].
  destruct (cut_cycle E x x l Hl Hi Hgt) as (p & c & r & Hc' & Hr & Hic & Hir & Hlc & Hlr & ->).
  pose proof (IH _ Hlc p c eq_refl Hc' Hic); pose proof (IH _ Hlr x r eq_refl Hr Hir); lia.
Qed.

Theorem shorten E u v l : incons E = false -> lwalk u v l -> incl l E ->
  exists l', lwalk u v l' /\ incl l' E /\ (length l' <= length E)%nat /\ weight l' <= weight l.
Proof.
  intros Hc; remember (length l) as n eqn:Hn; revert l Hn.
  induction n as [n IH] using (well_founded_induction lt_wf); intros l -> Hl Hi.
  destruct (Nat.le_gt_cases (length l) (length E)) as [Hle | Hgt];
    [exists l; repeat split; (exact Hl || exact Hi || exact Hle || lia) |].
  destruct (cut_cycle E u v l Hl Hi Hgt) as (p & c & r & Hc' & Hr & Hic & Hir & Hlc & Hlr & ->).
  pose proof (closed_nonneg E p c Hc Hc' Hic).
  destruct (IH _ Hlr r eq_refl Hr Hir) as (l' & H1 & H2 & H3 & H4);
    exists l'; repeat split; (exact H1 || exact H2 || exact H3 || lia).
Qed.

(** * The rounds' weights meet the edges *)

Theorem dist_triangle E u a b w z : incons E = false -> dist E (fuel E) u a = Some z ->
  In (a, b, w) E -> exists y, dist E (fuel E) u b = Some y /\ y <= z + w.
Proof.
  intros Hc Hz Hin.
  destruct (dist_walk _ _ _ _ _ Hz) as (m & _ & Hw).
  destruct (walk_lwalk _ _ _ _ _ (walk_snoc _ _ Hw Hin)) as (l & Hl & Hi & _ & Hwt).
  destruct (shorten E u b l Hc Hl Hi) as (l' & Hl' & Hi' & Hlen & Hle).
  destruct (dist_complete E (fuel E) _ _ _ _ (lwalk_walk E _ _ _ Hl' Hi') ltac:(unfold fuel; lia))
    as (y & Hy & Hyz).
  exists y; split; [exact Hy | lia].
Qed.

Theorem dist_self E u : incons E = false -> dist E (fuel E) u u = Some 0.
Proof.
  intros Hc.
  destruct (dist_complete E (fuel E) u u 0 0 (walk_nil E u) ltac:(lia)) as (y & Hy & Hy0).
  destruct (dist_walk _ _ _ _ _ Hy) as (m & _ & Hw).
  destruct (walk_lwalk _ _ _ _ _ Hw) as (l & Hl & Hi & _ & <-).
  pose proof (closed_nonneg E u l Hc Hl Hi); rewrite Hy; f_equal; lia.
Qed.
