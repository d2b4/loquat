(** Level expressions as maxima of atoms, and constraints as weighted
    edges, for D5-Lvl (part (l1) of docs/plans/d5-levels.md). An atom
    is a variable or zero plus an offset, and a level's normal form
    [lnf] lists atoms whose maximum is its value: each is below it
    ([lnf_le]) and one attains it ([lnf_attained]). A constraint
    [e1 + k ≤ e2] whose right side is one atom gives an edge
    [u ≤ v + w] from each atom of [e1] ([le_edges]), valid at every
    assignment meeting the constraint ([gedges_valid]); a maximum on
    the right gives none here, and LevelEntail.v splits it by cases.

    Source: Written here, following the scratch file `LevelEntail.v` of
    the experiment docs/experiments/level-variables.md, its normal form
    and edges. Constraints [u ≤ v + w] between variables are difference
    constraints, decided by shortest paths in LevelPaths.v.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat ZArith.
From Loquat.MLTTTarget.Levels Require Import LevelExpr.

(** * Level expressions as maxima of atoms *)

(** A node is a level variable or the constant zero; an atom is a node
    plus an offset, and a level expression is the maximum of its atoms. *)
Definition node : Type := option nat.
Definition atom : Type := (node * nat)%type.

Definition nval (s : nat -> nat) (u : node) : nat := match u with None => 0 | Some x => s x end.
Definition aval (s : nat -> nat) (a : atom) : nat := nval s (fst a) + snd a.

Fixpoint lnf (e : lvl) : list atom :=
  match e with
  | LVar n => cons (Some n, 0) nil
  | LNum k => cons (None, k) nil
  | LSucc e => map (fun a => (fst a, S (snd a))) (lnf e)
  | LMax e1 e2 => lnf e1 ++ lnf e2
  end.

Lemma lnf_le s e a : In a (lnf e) -> aval s a <= leval s e.
Proof.
  revert a; induction e as [n | k | e IH | e1 IH1 e2 IH2]; cbn; intros a Ha.
  - destruct Ha as [<- | []]; unfold aval; cbn; lia.
  - destruct Ha as [<- | []]; unfold aval; cbn; lia.
  - apply in_map_iff in Ha as (b & <- & Hb); specialize (IH _ Hb); unfold aval in *; cbn; lia.
  - apply in_app_or in Ha as [Ha | Ha]; [specialize (IH1 _ Ha) | specialize (IH2 _ Ha)]; lia.
Qed.

Lemma lnf_attained s e : exists a, In a (lnf e) /\ aval s a = leval s e.
Proof.
  induction e as [n | k | e IH | e1 IH1 e2 IH2]; cbn.
  - exists (Some n, 0); split; [left; reflexivity | unfold aval; cbn; lia].
  - exists (None, k); split; [left; reflexivity | reflexivity].
  - destruct IH as (a & Ha & E); exists (fst a, S (snd a)); split; [apply (in_map (fun a => (fst a, S (snd a))) _ _ Ha) |].
    unfold aval in *; cbn; lia.
  - destruct IH1 as (a1 & H1 & E1), IH2 as (a2 & H2 & E2).
    destruct (Nat.le_ge_cases (leval s e1) (leval s e2)).
    + exists a2; split; [apply in_or_app; right; exact H2 | lia].
    + exists a1; split; [apply in_or_app; left; exact H1 | lia].
Qed.

(** * Constraints as weighted edges *)

(** An edge [(u, v, w)] says [u ≤ v + w], with [w] an integer. *)
Definition edge : Type := (node * node * Z)%type.

Definition evalid (s : nat -> nat) (ed : edge) : Prop :=
  let '(u, v, w) := ed in (Z.of_nat (nval s u) <= Z.of_nat (nval s v) + w)%Z.

(** [a + k ≤ b] for atoms. *)
Definition aedge (k : nat) (a b : atom) : edge :=
  (fst a, fst b, (Z.of_nat (snd b) - Z.of_nat (snd a) - Z.of_nat k)%Z).

(** [e1 + k ≤ e2] gives an edge from each atom of [e1] when [e2] is one
    atom. A maximum on the right is a disjunction, which edges cannot
    say, and such a constraint gives none. *)
Definition le_edges (k : nat) (e1 e2 : lvl) : list edge :=
  match lnf e2 with
  | cons b nil => map (fun a => aedge k a b) (lnf e1)
  | _ => nil
  end.

Lemma le_edges_valid s k e1 e2 : leval s e1 + k <= leval s e2 ->
  forall ed, In ed (le_edges k e1 e2) -> evalid s ed.
Proof.
  intros H ed; unfold le_edges.
  destruct (lnf_attained s e2) as (b' & Hb' & Eb).
  destruct (lnf e2) as [| b [| b2 l]]; [intros [] | | intros []].
  destruct Hb' as [<- | []]; intros Hin; apply in_map_iff in Hin as (a & <- & Ha).
  pose proof (lnf_le s _ _ Ha); unfold evalid, aedge, aval in *; lia.
Qed.

Definition cedges (c : cstr) : list edge :=
  match c with
  | CLt e1 e2 => le_edges 1 e1 e2
  | CLe e1 e2 => le_edges 0 e1 e2
  | CEq e1 e2 => le_edges 0 e1 e2 ++ le_edges 0 e2 e1
  end.

Lemma cedges_valid s c : csat1 s c -> forall ed, In ed (cedges c) -> evalid s ed.
Proof.
  destruct c; cbn; intros H ed Hin.
  - apply (le_edges_valid _ 1 e1 e2); [lia | exact Hin].
  - apply (le_edges_valid _ 0 e1 e2); [lia | exact Hin].
  - apply in_app_or in Hin as [Hin | Hin]; [apply (le_edges_valid _ 0 e1 e2) | apply (le_edges_valid _ 0 e2 e1)];
      (lia || exact Hin).
Qed.

Definition enodes (E : list edge) : list node :=
  flat_map (fun ed => let '(u, v, _) := ed in cons u (cons v nil)) E.

(** The constraints' edges, and [0 ≤ u] for each node of them and of
    [us]. *)
Definition gedges (C : list cstr) (us : list node) : list edge :=
  let E := flat_map cedges C in E ++ map (fun u => (None, u, 0%Z)) (us ++ enodes E).

Lemma gedges_valid s C us : csat s C -> forall ed, In ed (gedges C us) -> evalid s ed.
Proof.
  intros Hs ed Hin; apply in_app_or in Hin as [Hin | Hin].
  - apply in_flat_map in Hin as (c & Hc & Hin); exact (cedges_valid _ _ (Hs _ Hc) _ Hin).
  - apply in_map_iff in Hin as (u & <- & _); cbn; lia.
Qed.
