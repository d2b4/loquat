(** Vectors of bounds, for NumFuzz's checker: one bound for each
    variable, met by a vector of sensitivities on the variables of a
    context. A vector below a sum, a scaled vector or a scaled sum of
    bounds splits into vectors meeting the parts, each zero outside the
    context; a scaled sum splits at one scale for all coordinates and a
    monad grade together ([common_scale]).

    Source: Written here, for the strict lower bounds of the owner
    decision of 2026-10-21 (docs/process/backlog.md), as
    NumFuzz.Bounds.

    System: NumFuzz. Layer: algorithms.
    Dependencies: NumFuzz.Typing, NumFuzz.Bounds, NumFuzz.ScaledBounds,
    Fuzz.Grade, LibGrades.Grades, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Typing Bounds ScaledBounds.

(** * Vectors of bounds *)

Local Open Scope nat_scope.

Definition bvec : Type := nat -> bnd.

(** [vsat n g u]: the vector [g] meets [u] at each of the first [n]
    variables. *)
Definition vsat (n : nat) (g : vec) (u : bvec) : Prop :=
  forall x, x < n -> sat (g x) (u x).

Definition bzero : bvec := fun _ => ge gzero.

Definition bvar (x : nat) : bvec :=
  fun y => if Nat.eqb y x then ge gone else ge gzero.

Lemma vsat_bmax n g u d :
  vsat n g (fun x => bmax (u x) (d x)) -> vsat n g u /\ vsat n g d.
Proof.
  intros H. split; intros x Hx; apply (proj1 (sat_bmax _ _ _) (H x Hx)).
Qed.

(** A vector below a sum of bounds splits into vectors meeting them,
    each zero outside the first [n] variables. *)
Lemma split_add n g u d : vsat n g (fun x => badd (u x) (d x)) ->
  exists g1 g2, vsat n g1 u /\ vsat n g2 d /\ vle (vadd g1 g2) g.
Proof.
  intros H.
  destruct (fin_choice (gzero, gzero) n (fun x p =>
    sat (Datatypes.fst p) (u x) /\ sat (Datatypes.snd p) (d x) /\
    gle (gadd (Datatypes.fst p) (Datatypes.snd p)) (g x))) as [f Hf].
  { intros x Hx.
    destruct (proj1 (sat_badd _ _ _) (H x Hx)) as (r1 & r2 & Hr).
    now exists (r1, r2). }
  exists (fun x => if x <? n then Datatypes.fst (f x) else gzero),
    (fun x => if x <? n then Datatypes.snd (f x) else gzero).
  split; [|split]; [intros x Hx; apply Nat.ltb_lt in Hx as E; rewrite E;
    apply Hf, Hx ..|].
  intros x. unfold Grades.vadd.
  destruct (Nat.ltb_spec x n); [apply Hf; assumption|]. rewrite add_zero_l. apply le_zero.
Qed.

Lemma split_mul n g s u : vsat n g (fun x => bmul (ge s) (u x)) ->
  exists g1, vsat n g1 u /\ vle (vscale s g1) g.
Proof.
  intros H.
  destruct (fin_choice gzero n (fun x a =>
    sat a (u x) /\ gle (gmul s a) (g x))) as [f Hf].
  { intros x Hx.
    destruct (proj1 (sat_bmul _ _ _) (H x Hx)) as (s' & a & Hs & Ha & Hr).
    exists a. split; [exact Ha|]. eapply le_trans; [|exact Hr]. apply mul_mono; [exact Hs | apply le_refl]. }
  exists (fun x => if x <? n then f x else gzero). split.
  - intros x Hx. apply Nat.ltb_lt in Hx as E. rewrite E. apply Hf, Hx.
  - intros x. unfold Grades.vscale.
    destruct (Nat.ltb_spec x n); [apply Hf; assumption|]. rewrite mul_zero_r. apply le_zero.
Qed.

(** A vector below [c * u + d], and a monad grade [m] below [c * ub +
    db], split at one scale within [c]. *)
Lemma split_scaled n c u d g ub db m :
  vsat n g (fun x => badd (bmul c (u x)) (d x)) ->
  sat m (badd (bmul c ub) db) ->
  exists s g1 g2 r q, sat s c /\ vsat n g1 u /\ vsat n g2 d /\
    vle (vadd (vscale s g1) g2) g /\
    sat r ub /\ sat q db /\ gle (gadd (gmul s r) q) m.
Proof.
  intros H Hm.
  destruct (common_scale c (S n) (fun x =>
    if x <? n then scaled_below (u x) (d x) (g x)
    else scaled_below ub db m)) as (s & Hs & Hall).
  { intros x _. destruct (x <? n); apply scaled_below_down. }
  { intros x Hx. destruct (Nat.ltb_spec x n).
    - apply scaled_below_sat, H. assumption.
    - apply scaled_below_sat, Hm. }
  pose proof (Hall n ltac:(lia)) as Hn. rewrite Nat.ltb_irrefl in Hn.
  destruct Hn as (r & q & Hr & Hq & Hrq).
  destruct (fin_choice (gzero, gzero) n (fun x p =>
    sat (Datatypes.fst p) (u x) /\ sat (Datatypes.snd p) (d x) /\
    gle (gadd (gmul s (Datatypes.fst p)) (Datatypes.snd p)) (g x))) as [f Hf].
  { intros x Hx. specialize (Hall x ltac:(lia)).
    apply Nat.ltb_lt in Hx. rewrite Hx in Hall.
    destruct Hall as (u' & d' & Hall). now exists (u', d'). }
  exists s, (fun x => if x <? n then Datatypes.fst (f x) else gzero),
    (fun x => if x <? n then Datatypes.snd (f x) else gzero), r, q.
  split; [exact Hs|]. split; [|split]; [intros x Hx; apply Nat.ltb_lt in Hx as E;
    rewrite E; apply Hf, Hx ..|].
  split; [|auto].
  intros x. unfold Grades.vadd, Grades.vscale.
  destruct (Nat.ltb_spec x n); [apply Hf; assumption|].
  rewrite mul_zero_r, add_zero_l. apply le_zero.
Qed.

Lemma sat_gt0 s : sat s (gt q0) -> s <> gzero.
Proof. intros H ->. discriminate H. Qed.

(** * Meeting scaled bounds *)

Lemma sat_scaled s c a u b d : sat s c -> sat a u -> sat b d ->
  sat (gadd (gmul s a) b) (badd (bmul c u) d).
Proof.
  intros Hs Ha Hb. apply sat_badd. exists (gmul s a), b.
  split; [|split; [exact Hb | apply le_refl]].
  apply sat_bmul. exists s, a. split; [exact Hs|].
  split; [exact Ha | apply le_refl].
Qed.

Lemma sat_pos s : s <> gzero -> sat s (gt q0).
Proof.
  destruct s as [a|]; cbn; intros H; [|exact I].
  apply nnq_pos. intros ->. apply H. reflexivity.
Qed.
