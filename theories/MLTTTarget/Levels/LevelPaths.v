(** Shortest paths by Bellman–Ford, for D5-Lvl (part (l1) of
    docs/plans/d5-levels.md): from a source node [u], each round
    [relax]es every edge, and [dist E n u v], after [n] rounds, is a
    weight [z] with [u ≤ v + z] at every assignment that makes the
    edges [E] valid ([dist_sound]). Each round is tabulated on the
    nodes before the next one starts ([tab]), so that evaluating [n]
    rounds takes time polynomial in [n].

    Source: Written here, following the scratch files `LevelEntail.v`
    (its rounds) and `LevelSplit.v` (their tabulation) of the
    experiment docs/experiments/level-variables.md, whose untabulated
    rounds this file does not keep.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat ZArith.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelAtoms.

(** * Shortest paths *)

Definition node_eqb (u v : node) : bool :=
  match u, v with
  | None, None => true
  | Some x, Some y => Nat.eqb x y
  | _, _ => false
  end.

Lemma node_eqb_eq u v : node_eqb u v = true -> u = v.
Proof. destruct u, v; cbn; try discriminate; [intros E; apply Nat.eqb_eq in E; subst |]; reflexivity. Qed.

Definition omin (o : option Z) (z : Z) : option Z :=
  match o with Some y => Some (Z.min y z) | None => Some z end.

(** One round of Bellman–Ford: [d v] bounds [u ≤ v + d v] for a fixed
    source [u]. *)
Definition relax (E : list edge) (d : node -> option Z) (v : node) : option Z :=
  fold_left (fun acc ed => let '(a, b, w) := ed in
    if node_eqb b v then match d a with Some z => omin acc (z + w) | None => acc end else acc)
    E (d v).

(** The rounds a shortest path needs: one more than the edges. *)
Definition fuel (E : list edge) : nat := S (length E).

(** [d] is sound from [u] at [s]: each weight it gives bounds [u]. *)
Definition sound_from (s : nat -> nat) (u : node) (d : node -> option Z) : Prop :=
  forall v z, d v = Some z -> (Z.of_nat (nval s u) <= Z.of_nat (nval s v) + z)%Z.

Lemma relax_sound s E d u : (forall ed, In ed E -> evalid s ed) -> sound_from s u d ->
  sound_from s u (relax E d).
Proof.
  intros HE Hd v; unfold relax.
  enough (G : forall L acc, (forall ed, In ed L -> evalid s ed) ->
    (forall z, acc = Some z -> (Z.of_nat (nval s u) <= Z.of_nat (nval s v) + z)%Z) ->
    forall z, fold_left (fun acc ed => let '(a, b, w) := ed in
      if node_eqb b v then match d a with Some z => omin acc (z + w) | None => acc end else acc) L acc = Some z ->
    (Z.of_nat (nval s u) <= Z.of_nat (nval s v) + z)%Z) by exact (G E (d v) HE (Hd v)).
  induction L as [| [[a b] w] L IH]; cbn; intros acc HL Hacc; [exact Hacc |].
  apply IH; [intros ed Hed; apply HL; right; exact Hed |].
  destruct (node_eqb b v) eqn:Eb; [apply node_eqb_eq in Eb; subst b | exact Hacc].
  destruct (d a) as [z0 |] eqn:Ea; [| exact Hacc].
  pose proof (Hd _ _ Ea) as H1; pose proof (HL _ (or_introl eq_refl)) as H2; cbn in H2.
  intros z Hz; destruct acc as [y |]; cbn in Hz; injection Hz as <-; [specialize (Hacc y eq_refl) |]; lia.
Qed.

(** * Tabulated rounds *)

(** A function on nodes, tabulated on the list [V]. *)
Definition tab (V : list node) (f : node -> option Z) : node -> option Z :=
  let l := map (fun v => (v, f v)) V in
  fun v => match find (fun p => node_eqb (fst p) v) l with Some p => snd p | None => None end.

Lemma tab_sound s u V f : sound_from s u f -> sound_from s u (tab V f).
Proof.
  intros H v z; unfold tab.
  destruct (find _ _) as [[v' o]|] eqn:E; [| discriminate].
  apply find_some in E as (Hin & Heq); apply in_map_iff in Hin as (v'' & Hv & _).
  injection Hv as H1 H2; subst; cbn in Heq; apply node_eqb_eq in Heq as ->; exact (H v z).
Qed.

(** [n] rounds from [u], each tabulated on [u] and the edges' nodes. *)
Definition dist (E : list edge) (n : nat) (u : node) : node -> option Z :=
  Nat.iter n (fun d => tab (cons u (enodes E)) (relax E d)) (fun v => if node_eqb v u then Some 0%Z else None).

Lemma dist_sound s E n u : (forall ed, In ed E -> evalid s ed) -> sound_from s u (dist E n u).
Proof.
  intros HE; induction n as [| n IH]; [| exact (tab_sound _ _ _ _ (relax_sound _ _ _ _ HE IH))].
  intros v z; cbn; destruct (node_eqb v u) eqn:Ev; [| discriminate].
  apply node_eqb_eq in Ev; subst v; intros [= <-]; lia.
Qed.
