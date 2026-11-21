(** The rounds of Bellman–Ford against walks, for D5-Lvl (part (l5a)
    of docs/plans/d5-levels.md): after [n] rounds from [u], the weight
    [dist E n u v] is that of a walk from [u] to [v] along the edges
    [E] with at most [n] edges ([dist_walk]), and no walk of at most
    [n] edges weighs less ([dist_complete]). The entailment's
    completeness builds on these.

    Source: Written here, the textbook correctness of Bellman–Ford's
    rounds stated for LevelPaths.v's tabulated rounds.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia ZArith.
From Loquat.MLTTTarget.Levels Require Import LevelAtoms LevelPaths.

Open Scope Z_scope.

(** [walk E u v m z]: a walk from [u] to [v] along [m] edges of [E],
    of total weight [z]. *)
Inductive walk (E : list edge) (u : node) : node -> nat -> Z -> Prop :=
| walk_nil : walk E u u 0 0
| walk_snoc {a b w m z} : walk E u a m z -> In (a, b, w) E ->
    walk E u b (S m) (z + w).

Example walk_two : walk ((None, Some 0%nat, 2) :: (Some 0%nat, Some 1%nat, -1) :: nil)
  None (Some 1%nat) 2 1.
Proof.
  change 1 with (0 + 2 + -1).
  eapply walk_snoc; [eapply walk_snoc; [apply walk_nil | left; reflexivity] | right; left; reflexivity].
Qed.

Lemma node_eqb_refl v : node_eqb v v = true.
Proof. destruct v as [x|]; cbn; [apply Nat.eqb_refl | reflexivity]. Qed.

(** A walk ends at its source or at the target of one of its edges. *)
Lemma walk_end E u v m z : walk E u v m z -> In v (cons u (enodes E)).
Proof.
  intros [| a b w m' z' _ Hin]; [left; reflexivity | right].
  apply in_flat_map; exists (a, b, w); split; [exact Hin | right; left; reflexivity].
Qed.

(** * One round *)

Section Relax.

Variables (E : list edge) (d : node -> option Z) (v : node).

Let step := fun (acc : option Z) (ed : edge) => let '(a, b, w) := ed in
  if node_eqb b v then match d a with Some z => omin acc (z + w) | None => acc end else acc.

Lemma relax_fold : relax E d v = fold_left step E (d v).
Proof. reflexivity. Qed.

Lemma fold_mono L acc y : acc = Some y ->
  exists z, fold_left step L acc = Some z /\ z <= y.
Proof.
  revert acc y; induction L as [| [[a b] w] L IH]; cbn; intros acc y Hacc.
  - exists y; split; [exact Hacc | lia].
  - destruct (node_eqb b v); [destruct (d a) as [z0 |] |]; [| exact (IH _ _ Hacc) | exact (IH _ _ Hacc)].
    subst acc; destruct (IH (Some (Z.min y (z0 + w))) _ eq_refl) as (z & Hz & Hle).
    exists z; split; [exact Hz | lia].
Qed.

Lemma fold_edge L acc a w y : In (a, v, w) L -> d a = Some y ->
  exists z, fold_left step L acc = Some z /\ z <= y + w.
Proof.
  revert acc; induction L as [| [[a' b] w'] L IH]; cbn; intros acc Hin Ha; [contradiction |].
  destruct Hin as [Heq | Hin]; [| exact (IH _ Hin Ha)].
  injection Heq as -> -> ->; rewrite node_eqb_refl, Ha.
  destruct (fold_mono L (omin acc (y + w)) (match acc with Some x => Z.min x (y + w) | None => y + w end))
    as (z & Hz & Hle); [destruct acc; reflexivity |].
  exists z; split; [exact Hz | destruct acc; lia].
Qed.

Lemma fold_from L acc z : fold_left step L acc = Some z ->
  acc = Some z \/ exists a w y, In (a, v, w) L /\ d a = Some y /\ z = y + w.
Proof.
  revert acc; induction L as [| [[a b] w] L IH]; cbn; intros acc Hz; [left; exact Hz |].
  destruct (node_eqb b v) eqn:Eb; [destruct (d a) as [y |] eqn:Ea |].
  - apply node_eqb_eq in Eb; subst b.
    destruct (IH _ Hz) as [H | (a' & w' & y' & Hin & Ha' & ->)];
      [| right; exists a', w', y'; split; [right; exact Hin | split; [exact Ha' | reflexivity]]].
    destruct acc as [x |]; cbn in H; injection H as H.
    + destruct (Z.min_spec x (y + w)) as [[_ Hm] | [_ Hm]]; rewrite Hm in H; subst z;
        [left; reflexivity | right; exists a, w, y; split; [left; reflexivity | split; [exact Ea | reflexivity]]].
    + right; exists a, w, y; split; [left; reflexivity | split; [exact Ea | lia]].
  - destruct (IH _ Hz) as [H | (a' & w' & y' & Hin & Ha' & ->)]; [left; exact H |].
    right; exists a', w', y'; split; [right; exact Hin | split; [exact Ha' | reflexivity]].
  - destruct (IH _ Hz) as [H | (a' & w' & y' & Hin & Ha' & ->)]; [left; exact H |].
    right; exists a', w', y'; split; [right; exact Hin | split; [exact Ha' | reflexivity]].
Qed.

End Relax.

(** A tabulated function agrees with the function on its list. *)
Lemma tab_in V f v : In v V -> tab V f v = f v.
Proof.
  intros Hv; unfold tab.
  destruct (find _ _) as [[v' o] |] eqn:E.
  - apply find_some in E as (Hin & Heq); apply in_map_iff in Hin as (v'' & Hv' & _).
    injection Hv' as -> <-; cbn in Heq; apply node_eqb_eq in Heq as ->; reflexivity.
  - exfalso; eapply find_none in E; [| apply in_map_iff; exists v; split; [reflexivity | exact Hv]].
    cbn in E; rewrite node_eqb_refl in E; discriminate.
Qed.

Lemma dist_S E n u : dist E (S n) u = tab (cons u (enodes E)) (relax E (dist E n u)).
Proof. reflexivity. Qed.

(** * The rounds against walks *)

(** Every weight the rounds give is a walk's, of at most as many edges. *)
Theorem dist_walk E n u v z : dist E n u v = Some z ->
  exists m, (m <= n)%nat /\ walk E u v m z.
Proof.
  revert v z; induction n as [| n IH]; intros v z Hz.
  - cbn in Hz; destruct (node_eqb v u) eqn:Ev; [| discriminate].
    apply node_eqb_eq in Ev; subst v; injection Hz as <-; exists 0%nat; split; [lia | constructor].
  - rewrite dist_S in Hz; unfold tab in Hz.
    destruct (find _ _) as [[v' o] |] eqn:E'; [| discriminate].
    apply find_some in E' as (Hin & Heq); apply in_map_iff in Hin as (v'' & Hv' & _).
    injection Hv' as -> <-; cbn in Heq; apply node_eqb_eq in Heq as ->.
    rewrite relax_fold in Hz; apply fold_from in Hz as [Hz | (a & w & y & Hin & Ha & ->)].
    + destruct (IH _ _ Hz) as (m & Hm & Hw); exists m; split; [lia | exact Hw].
    + destruct (IH _ _ Ha) as (m & Hm & Hw); exists (S m); split; [lia | exact (walk_snoc _ _ Hw Hin)].
Qed.

(** No walk of at most [n] edges weighs less than the rounds' weight. *)
Theorem dist_complete E n u v m z : walk E u v m z -> (m <= n)%nat ->
  exists y, dist E n u v = Some y /\ y <= z.
Proof.
  revert v m z; induction n as [| n IH]; intros v m z Hw Hm.
  - inversion Hw as [| a b w m' z' _ _ Hm']; subst; [| lia].
    exists 0; cbn; rewrite node_eqb_refl; split; [reflexivity | lia].
  - rewrite dist_S, (tab_in _ _ _ (walk_end _ _ _ _ _ Hw)), relax_fold.
    destruct (Nat.le_gt_cases m n) as [Hle | Hgt].
    + destruct (IH _ _ _ Hw Hle) as (y & Hy & Hyz).
      destruct (fold_mono (dist E n u) v E _ _ Hy) as (y' & Hy' & Hle').
      exists y'; split; [exact Hy' | lia].
    + inversion Hw as [| a b w m' z' Hw' Hin]; subst; [lia |].
      destruct (IH _ _ _ Hw' ltac:(lia)) as (y & Hy & Hyz).
      destruct (fold_edge (dist E n u) v E (dist E n u v) a w y Hin Hy) as (y' & Hy' & Hle').
      exists y'; split; [exact Hy' | lia].
Qed.
