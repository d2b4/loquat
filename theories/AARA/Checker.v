(** A checker for amortized resource analysis, proved sound and
    complete, so typing with a given bound is decidable. With the
    binders annotated, the only choices are how to share the potential
    of each variable and how to divide the bound between subterms, and
    there are finitely many of both.

    Source: Written here, following the checker of `STLC/Checker.v`,
    with the sharings of Hoffmann, Aehlig and Hofmann (Multivariate
    Amortized Resource Analysis, POPL 2011, preprint of 2010-11-08, §6,
    Lemma 6, p. 8) enumerated. Their inference of annotations by linear
    programming (§7) is not attempted.

    System: AARA. Layer: algorithms.
    Dependencies: AARA.Syntax, AARA.Typing, AARA.Sharing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Arith Lia.
From Loquat.AARA Require Import Syntax Typing Sharing.
Import ListNotations.

Section Checker.
Variable sig : nat -> fdecl.
Local Notation has_type := (has_type sig).

(** * The checker *)

Fixpoint check (G : ctx) (t : tm) (A : ty) (q : nat) {struct t} : bool :=
  match t with
  | var x => match nth_error G x with Some B => ty_eqb B A | None => false end
  | unit => ty_eqb A TUnit
  | tt | ff => ty_eqb A TBool
  | nil => match A with TList _ _ => true | _ => false end
  | pair t u =>
      match A with
      | TPair A1 A2 => split_exists G q (fun G1 G2 q1 =>
          check G1 t A1 q1 && check G2 u A2 (q - q1))
      | _ => false
      end
  | cons t u =>
      match A with
      | TList p A1 => (p <=? q) && split_exists G (q - p) (fun G1 G2 q1 =>
          check G1 t A1 q1 && check G2 u (TList p A1) (q - p - q1))
      | _ => false
      end
  | ite c t e => split_exists G q (fun G1 G2 q1 =>
      check G1 c TBool q1 && check G2 t A (q - q1) && check G2 e A (q - q1))
  | matchp A1 B1 t u => split_exists G q (fun G1 G2 q1 =>
      check G1 t (TPair A1 B1) q1 && check (B1 :: A1 :: G2) u A (q - q1))
  | matchl p A1 t u v => split_exists G q (fun G1 G2 q1 =>
      check G1 t (TList p A1) q1 && check G2 u A (q - q1) &&
      check (TList p A1 :: A1 :: G2) v A (q - q1 + p))
  | letin B t u => split_exists G q (fun G1 G2 q1 =>
      check G1 t B q1 && check (B :: G2) u A (q - q1))
  | call f t => ty_eqb A (fcod (sig f)) && (fcost (sig f) <=? q) &&
      check G t (fdom (sig f)) (q - fcost (sig f))
  | tick n => ty_eqb A TUnit && (n <=? q)
  end.

Ltac unpack :=
  repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
  | H : ty_eqb _ _ = true |- _ => apply ty_eqb_spec in H; subst
  | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
  | H : split_exists _ _ _ = true |- _ =>
      apply split_exists_spec in H as (? & ? & ? & ? & ? & ?)
  end.

Theorem check_sound t : forall G A q, check G t A q = true -> has_type G t A q.
Proof.
  induction t as [x | | | | t IHt u IHu | | t IHt u IHu | c IHc t IHt e IHe
                 | A1 B1 t IHt u IHu | p A1 t IHt u IHu v IHv | B t IHt u IHu
                 | f t IHt | n];
    intros G A q H; simpl in H.
  - destruct (nth_error G x) eqn:E; [| discriminate]. unpack.
    eapply T_sub; [constructor; exact E | lia].
  - unpack. eapply T_sub; [constructor | lia].
  - unpack. eapply T_sub; [constructor | lia].
  - unpack. eapply T_sub; [constructor | lia].
  - destruct A; try discriminate. unpack.
    eapply T_sub; [eapply T_pair; eauto | lia].
  - destruct A; try discriminate. eapply T_sub; [constructor | lia].
  - destruct A; try discriminate. unpack.
    eapply T_sub; [eapply T_cons; eauto | lia].
  - unpack. eapply T_sub; [eapply T_ite; eauto | lia].
  - unpack. eapply T_sub; [eapply T_matchp; eauto | lia].
  - unpack. eapply T_sub; [eapply T_matchl; eauto | lia].
  - unpack. eapply T_sub; [eapply T_let; eauto | lia].
  - unpack. eapply T_sub; [apply T_call; eauto | lia].
  - unpack. eapply T_sub; [constructor | lia].
Qed.

Ltac pack :=
  repeat match goal with
  | |- _ && _ = true => apply andb_true_iff; split
  | |- ty_eqb _ _ = true => apply ty_eqb_spec; reflexivity
  | |- (_ <=? _) = true => apply Nat.leb_le; lia
  end.

Lemma split_exists_mono G q q' (k k' : ctx -> ctx -> nat -> bool) : q <= q' ->
  (forall G1 G2 q1, q1 <= q -> k G1 G2 q1 = true -> k' G1 G2 q1 = true) ->
  split_exists G q k = true -> split_exists G q' k' = true.
Proof.
  intros Hq Hk H. apply split_exists_spec in H as (G1 & G2 & q1 & Hs & Hq1 & H).
  apply split_exists_spec. exists G1, G2, q1. repeat split; auto; lia.
Qed.

(** More resources never hurt. *)
Lemma check_mono t : forall G A q q', check G t A q = true -> q <= q' ->
  check G t A q' = true.
Proof.
  induction t as [x | | | | t IHt u IHu | | t IHt u IHu | c IHc t IHt e IHe
                 | A1 B1 t IHt u IHu | p A1 t IHt u IHu v IHv | B t IHt u IHu
                 | f t IHt | n];
    intros G A q q' H Hq; simpl in H |- *; auto;
    try (revert H; apply split_exists_mono; [lia |];
         intros G1 G2 q1 Hq1 Hk; unpack; pack;
         solve [eauto | eapply IHt; [eassumption | lia]
               | eapply IHu; [eassumption | lia]
               | eapply IHe; [eassumption | lia]
               | eapply IHv; [eassumption | lia]]).
  - destruct A; try discriminate. revert H. apply split_exists_mono; [lia |].
    intros G1 G2 q1 Hq1 Hk. unpack. pack; [assumption |].
    eapply IHu; [eassumption | lia].
  - destruct A; try discriminate. apply andb_true_iff in H as [Hp H].
    apply Nat.leb_le in Hp. pack. revert H. apply split_exists_mono; [lia |].
    intros G1 G2 q1 Hq1 Hk. unpack. pack; [assumption |].
    eapply IHu; [eassumption | lia].
  - unpack. pack. eapply IHt; [eassumption | lia].
  - unpack. pack.
Qed.

Theorem check_complete G t A q : has_type G t A q -> check G t A q = true.
Proof.
  induction 1 as [G x A Hx | G | G | G | G G1 G2 A B t u q1 q2 Hs Ht IHt Hu IHu
                 | G p A | G G1 G2 p A t u q1 q2 Hs Ht IHt Hu IHu
                 | G G1 G2 B c t e q1 q2 Hs Hc IHc Ht IHt He IHe
                 | G G1 G2 A B C t u q1 q2 Hs Ht IHt Hu IHu
                 | G G1 G2 p A C t u v q1 q2 Hs Ht IHt Hu IHu Hv IHv
                 | G G1 G2 A B t u q1 q2 Hs Ht IHt Hu IHu
                 | G f t q Ht IHt | G n | G t A q q' Ht IHt Hle]; simpl.
  - rewrite Hx. pack.
  - pack.
  - pack.
  - pack.
  - apply split_exists_spec. exists G1, G2, q1.
    split; [exact Hs | split; [lia |]].
    replace (q1 + q2 - q1) with q2 by lia. pack; assumption.
  - reflexivity.
  - pack. apply split_exists_spec. exists G1, G2, q1.
    split; [exact Hs | split; [lia |]].
    replace (q1 + q2 + p - p - q1) with q2 by lia. pack; assumption.
  - apply split_exists_spec. exists G1, G2, q1.
    split; [exact Hs | split; [lia |]].
    replace (q1 + q2 - q1) with q2 by lia. pack; assumption.
  - apply split_exists_spec. exists G1, G2, q1.
    split; [exact Hs | split; [lia |]].
    replace (q1 + q2 - q1) with q2 by lia. pack; assumption.
  - apply split_exists_spec. exists G1, G2, q1.
    split; [exact Hs | split; [lia |]].
    replace (q1 + q2 - q1) with q2 by lia. pack; assumption.
  - apply split_exists_spec. exists G1, G2, q1.
    split; [exact Hs | split; [lia |]].
    replace (q1 + q2 - q1) with q2 by lia. pack; assumption.
  - pack. replace (q + fcost (sig f) - fcost (sig f)) with q by lia.
    exact IHt.
  - pack.
  - eapply check_mono; eassumption.
Qed.

Theorem check_correct G t A q : check G t A q = true <-> has_type G t A q.
Proof. split; [apply check_sound | apply check_complete]. Qed.

Theorem has_type_dec G t A q : {has_type G t A q} + {~ has_type G t A q}.
Proof.
  destruct (check G t A q) eqn:E.
  - left. now apply check_sound.
  - right. intros H. apply check_complete in H. congruence.
Defined. (* computes: a decider, run by reduction *)

End Checker.

(** * Examples *)

(** The body of [walk] checks at cost zero against its declared type,
    and a list of two units needs at least two units of resources. *)
Example walk_body_checks :
  check walk_sig [TList 1 TUnit] walk_body TUnit 0 = true.
Proof. reflexivity. Qed.

Example two_units_needs_two :
  check walk_sig [] two_units (TList 1 TUnit) 1 = false /\
  check walk_sig [] two_units (TList 1 TUnit) 2 = true.
Proof. split; reflexivity. Qed.
