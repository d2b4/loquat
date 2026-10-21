(** The finitely many ways to share a type or split a context, and
    the finitely many ways to divide a bound between two subterms. The
    checker of `AARA/Checker.v` searches them.

    Source: Written here, enumerating the sharing operation of Hoffmann,
    Aehlig and Hofmann (Multivariate Amortized Resource Analysis, POPL
    2011, preprint of 2010-11-08, §6, Lemma 6, p. 8) for linear
    potential.

    System: AARA. Layer: algorithms.
    Dependencies: AARA.Syntax, AARA.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Arith Lia.
From Loquat.AARA Require Import Syntax Typing.
Import ListNotations.

(** * Enumerating sharings *)

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality; apply Nat.eq_dec. Defined. (* computes: a decider, run by reduction *)

Definition ty_eqb (A B : ty) : bool := if ty_eq_dec A B then true else false.

Lemma ty_eqb_spec A B : ty_eqb A B = true <-> A = B.
Proof.
  unfold ty_eqb. destruct (ty_eq_dec A B); split; intros H;
    congruence || discriminate || reflexivity.
Qed.

Fixpoint shares (A : ty) : list (ty * ty) :=
  match A with
  | TUnit => [(TUnit, TUnit)]
  | TBool => [(TBool, TBool)]
  | TPair A B =>
      flat_map (fun a => map (fun b => (TPair (fst a) (fst b),
                                        TPair (snd a) (snd b))) (shares B))
        (shares A)
  | TList p A =>
      flat_map (fun p1 =>
          map (fun a => (TList p1 (fst a), TList (p - p1) (snd a))) (shares A))
        (seq 0 (S p))
  end.

Lemma shares_sound A A1 A2 : In (A1, A2) (shares A) -> share A A1 A2.
Proof.
  revert A1 A2. induction A as [| | A IHA B IHB | p A IHA]; intros A1 A2 H;
    cbn [shares] in H.
  - destruct H as [H | []]. injection H as <- <-. constructor.
  - destruct H as [H | []]. injection H as <- <-. constructor.
  - apply in_flat_map in H as ([a1 a2] & Ha & H).
    apply in_map_iff in H as ([b1 b2] & E & Hb). injection E as <- <-.
    constructor; auto.
  - apply in_flat_map in H as (p1 & Hp & H). apply in_seq in Hp.
    apply in_map_iff in H as ([a1 a2] & E & Ha). injection E as <- <-.
    constructor; [lia | auto].
Qed.

Lemma shares_complete A A1 A2 : share A A1 A2 -> In (A1, A2) (shares A).
Proof.
  induction 1 as [| | A B A1 A2 B1 B2 HA IHA HB IHB
                 | p p1 p2 A A1 A2 Hp HA IHA];
    cbn [shares]; try (now left).
  - apply in_flat_map. exists (A1, A2). split; [exact IHA |].
    apply in_map_iff. exists (B1, B2). auto.
  - apply in_flat_map. exists p1. split; [apply in_seq; lia |].
    apply in_map_iff. exists (A1, A2). split; [| exact IHA].
    simpl. do 2 f_equal. lia.
Qed.

Fixpoint splits (G : ctx) : list (ctx * ctx) :=
  match G with
  | [] => [([], [])]
  | A :: G =>
      flat_map (fun a => map (fun g => (fst a :: fst g, snd a :: snd g))
                           (splits G))
        (shares A)
  end.

Lemma splits_sound G G1 G2 : In (G1, G2) (splits G) -> split G G1 G2.
Proof.
  revert G1 G2. induction G as [| A G IH]; intros G1 G2 H; simpl in H.
  - destruct H as [H | []]. injection H as <- <-. constructor.
  - apply in_flat_map in H as ([a1 a2] & Ha & H).
    apply in_map_iff in H as ([g1 g2] & E & Hg). injection E as <- <-.
    constructor; [apply shares_sound | apply IH]; assumption.
Qed.

Lemma splits_complete G G1 G2 : split G G1 G2 -> In (G1, G2) (splits G).
Proof.
  induction 1 as [| A A1 A2 G G1 G2 Hsh Hs IH]; simpl; auto.
  apply in_flat_map. exists (A1, A2). split; [now apply shares_complete |].
  apply in_map_iff. exists (G1, G2). auto.
Qed.

(** [split_exists G q k]: some split of [G] and some part [q1 <= q] of
    the bound satisfy [k]. *)
Definition split_exists (G : ctx) (q : nat) (k : ctx -> ctx -> nat -> bool) :=
  existsb (fun gs => existsb (fun q1 => k (fst gs) (snd gs) q1) (seq 0 (S q)))
    (splits G).

Lemma split_exists_spec G q k : split_exists G q k = true <->
  exists G1 G2 q1, split G G1 G2 /\ q1 <= q /\ k G1 G2 q1 = true.
Proof.
  unfold split_exists. rewrite existsb_exists. split.
  - intros ([G1 G2] & Hin & H). apply existsb_exists in H as (q1 & Hq & H).
    apply in_seq in Hq. exists G1, G2, q1.
    repeat split; [now apply splits_sound | lia | exact H].
  - intros (G1 & G2 & q1 & Hs & Hq & H). exists (G1, G2).
    split; [now apply splits_complete |].
    apply existsb_exists. exists q1. split; [apply in_seq; lia | exact H].
Qed.
