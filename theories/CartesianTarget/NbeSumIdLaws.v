(** The laws of the clauses of C5's completeness model at sums and
    identity types (NbePer.v), and [per], what it means that a relation
    on computations is symmetric and transitive: at most one of a head
    or a neutral is read, a neutral and a cofibration at most once, so
    [sum_at] and [id_at] are symmetric and transitive when the relations
    of their parts are. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here. [per] and [per_releq] are C4's, from its
    NbePerSym.v (CartesianUniverses); the rest is new with C5's types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianTarget Require Import FuelOrder.
From Loquat.CartesianTarget Require Export NbePerLevels.

(** A relation is a PER when it is symmetric and transitive. *)
Definition per (R : crel) : Prop :=
  (forall c c', R c c' -> R c' c) /\ (forall c c' c'', R c c' -> R c' c'' -> R c c'').

Lemma per_releq R R' : releq R R' -> per R' -> per R.
Proof.
  intros E [Hs Ht]; split.
  - intros c c' H; apply E, Hs, E, H.
  - intros c c' c'' H H'; apply E; eapply Ht; apply E; eassumption.
Qed.

(** * What a monotone computation reads *)

Section Mono.

Variables (c : comp).
Hypothesis Hc : cmono c.

(** Two fuels at which [c] reads, and their maximum. *)
Lemma cmax m m' : rle (c m dvar) (c (max m m') dvar) /\ rle (c m' dvar) (c (max m m') dvar).
Proof. split; apply Hc; [apply Nat.le_max_l | apply Nat.le_max_r]. Qed.

Lemma cinl_cinr : cinl c -> cinr c -> False.
Proof.
  intros (m & H) (m' & H'); destruct (cmax m m') as [L L'].
  pose proof (is_rinl_le rle_order _ _ L H) as E; pose proof (is_rinr_le rle_order _ _ L' H') as E'.
  destruct (c (max m m') dvar); discriminate.
Qed.

Lemma cinl_cneut e : cinl c -> cneut c e -> False.
Proof.
  intros (m & H) (m' & A & rho & delta & N); destruct (cmax m m') as [L L'].
  pose proof (is_rinl_le rle_order _ _ L H) as E.
  rewrite N in L'; destruct (c (max m m') dvar) as [| | | | | | | | | | |]; try discriminate.
  simpl in L'; contradiction.
Qed.

Lemma cinr_cneut e : cinr c -> cneut c e -> False.
Proof.
  intros (m & H) (m' & A & rho & delta & N); destruct (cmax m m') as [L L'].
  pose proof (is_rinr_le rle_order _ _ L H) as E.
  rewrite N in L'; destruct (c (max m m') dvar) as [| | | | | | | | | | |]; try discriminate.
  simpl in L'; contradiction.
Qed.

Lemma cidp_cneut cf e : cidp c cf -> cneut c e -> False.
Proof.
  intros (m & p & H) (m' & A & rho & delta & N); destruct (cmax m m') as [L L'].
  rewrite H in L; rewrite N in L'.
  destruct (ridpair_head_le rle_order _ _ _ L) as (p' & E).
  rewrite E in L'; simpl in L'; contradiction.
Qed.

Lemma cidp_unique cf cf' : cidp c cf -> cidp c cf' -> cf = cf'.
Proof.
  intros (m & p & H) (m' & p' & H'); destruct (cmax m m') as [L L'].
  rewrite H in L; rewrite H' in L'.
  destruct (ridpair_head_le rle_order _ _ _ L) as (p1 & E).
  destruct (ridpair_head_le rle_order _ _ _ L') as (p2 & E').
  rewrite E in E'; congruence.
Qed.

Lemma cneut_unique e e' : cneut c e -> cneut c e' -> e = e'.
Proof.
  intros (m & A & rho & delta & N) (m' & A' & rho' & delta' & N'); destruct (cmax m m') as [L L'].
  rewrite N in L; rewrite N' in L'.
  destruct (c (max m m') dvar); simpl in L, L'; try contradiction.
  destruct L as (_ & _ & -> & _), L' as (_ & _ & -> & _); reflexivity.
Qed.

End Mono.

(** * The clauses *)

Lemma sum_at_sym RA RB c c' : per RA -> per RB -> sum_at RA RB c c' -> sum_at RA RB c' c.
Proof.
  intros [SA _] [SB _] (Sc & Sc' & H); split; [exact Sc' | split; [exact Sc |]].
  destruct H as [(L & L' & Ha) | [(L & L' & Ha) | (e & N & N')]].
  - left; split; [exact L' | split; [exact L | apply SA, Ha]].
  - right; left; split; [exact L' | split; [exact L | apply SB, Ha]].
  - right; right; exists e; split; assumption.
Qed.

Lemma sum_at_trans RA RB c c' c'' : per RA -> per RB -> cmono c' ->
  sum_at RA RB c c' -> sum_at RA RB c' c'' -> sum_at RA RB c c''.
Proof.
  intros [_ TA] [_ TB] Mc (Sc & Sc' & H) (_ & Sc'' & H').
  split; [exact Sc | split; [exact Sc'' |]].
  destruct H as [(L & L' & Ha) | [(L & L' & Ha) | (e & N & N')]];
    destruct H' as [(M & M' & Hb) | [(M & M' & Hb) | (e' & P & P')]].
  - left; split; [exact L | split; [exact M' | exact (TA _ _ _ Ha Hb)]].
  - destruct (cinl_cinr _ Mc L' M).
  - destruct (cinl_cneut _ Mc _ L' (cneut_sum_cneut _ _ P)).
  - destruct (cinl_cinr _ Mc M L').
  - right; left; split; [exact L | split; [exact M' | exact (TB _ _ _ Ha Hb)]].
  - destruct (cinr_cneut _ Mc _ L' (cneut_sum_cneut _ _ P)).
  - destruct (cinl_cneut _ Mc _ M (cneut_sum_cneut _ _ N')).
  - destruct (cinr_cneut _ Mc _ M (cneut_sum_cneut _ _ N')).
  - right; right; rewrite (cneut_unique _ Mc _ _ (cneut_sum_cneut _ _ N') (cneut_sum_cneut _ _ P)) in N; exists e'; split; assumption.
Qed.

Lemma id_at_sym RP c c' : per RP -> id_at RP c c' -> id_at RP c' c.
Proof.
  intros [SP _] (Sc & Sc' & H); split; [exact Sc' | split; [exact Sc |]].
  destruct H as [(cf & cf' & L & L' & Hs & Ha) | (e & N & N')].
  - left; exists cf', cf; split; [exact L' | split; [exact L | split; [intros s; symmetry; apply Hs | apply SP, Ha]]].
  - right; exists e; split; assumption.
Qed.

Lemma id_at_trans RP c c' c'' : per RP -> cmono c' ->
  id_at RP c c' -> id_at RP c' c'' -> id_at RP c c''.
Proof.
  intros [_ TP] Mc (Sc & Sc' & H) (_ & Sc'' & H').
  split; [exact Sc | split; [exact Sc'' |]].
  destruct H as [(cf & cf' & L & L' & Hs & Ha) | (e & N & N')];
    destruct H' as [(cg & cg' & M & M' & Ht & Hb) | (e' & P & P')].
  - left; rewrite (cidp_unique _ Mc _ _ L' M) in Hs.
    exists cf, cg'; split; [exact L | split; [exact M' | split; [| exact (TP _ _ _ Ha Hb)]]].
    intros s; rewrite (Hs s); apply Ht.
  - destruct (cidp_cneut _ Mc _ _ L' (cneut_id_cneut _ _ P)).
  - destruct (cidp_cneut _ Mc _ _ M (cneut_id_cneut _ _ N')).
  - right; rewrite (cneut_unique _ Mc _ _ (cneut_id_cneut _ _ N') (cneut_id_cneut _ _ P)) in N; exists e'; split; assumption.
Qed.

(** * Examples *)

(** A computation that reads [RInl] at some fuel reads no [RInr]: the
    head of a monotone computation is unique. *)
Example cinl_not_cinr c : cmono c -> cinl c -> ~ cinr c.
Proof. intros Hc L R; exact (cinl_cinr _ Hc L R). Qed.
