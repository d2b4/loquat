(** A checker for the graded λ-calculus, proved sound and complete
    against typing and usage together, so both are decidable when the
    grades have decidable equality and order. Instead of guessing grade
    vectors, the checker infers the vector a term uses, with a side
    condition at each binder, and compares the given vector with it.

    Source: Written here, following the usage inference of
    `graded-type-theory` (Abel, Danielsson and Eriksson, A Graded Modal
    Dependent Type Theory with a Universe and Erasure, Formalized,
    PACMPL 7 (ICFP), 2023, article 220: Definition B.1 and Theorems B.2
    and B.3, pp. 220:33–34), which decides usage when the order is
    decidable, with the checks at binders of `Graded/UsageInference.v`
    in place of the paper's premise that the term is well-resourced, and
    the synthesizing checker of `STLC/Checker.v`. The given vector is a
    list of grades, one per variable of the context, so that the
    comparison is finite.

    System: Graded. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool Arith Lia.
From Loquat.Graded Require Import
  Semiring Syntax Typing Usage UsageInference.
Import ListNotations.

Section Checker.
Context {R : semiring}.
Variable gr_eq_dec : forall a b : R, {a = b} + {a <> b}.
Variable gle_dec : forall a b : R, {gle a b} + {~ gle a b}.
Implicit Types (G : @ctx R) (t u : @tm R) (g d : @vec R) (A B : @ty R).

(** * Type synthesis *)

Definition ty_eq_dec A B : {A = B} + {A <> B}.
Proof. decide equality; apply gr_eq_dec. Defined. (* computes: a decider, run by reduction *)

(** Grades are written on the terms, so every term synthesizes, and an
    eliminator also compares its grade with the one in its argument's
    type. *)
Fixpoint infer G t : option ty :=
  match t with
  | var x => nth_error G x
  | lam r A t =>
      match infer (A :: G) t with
      | Some B => Some (TArr r A B)
      | None => None
      end
  | app t r u =>
      match infer G t, infer G u with
      | Some (TArr r' A B), Some A' =>
          if gr_eq_dec r r' then if ty_eq_dec A A' then Some B else None
          else None
      | _, _ => None
      end
  | unit => Some TUnit
  | box r t =>
      match infer G t with
      | Some A => Some (TBox r A)
      | None => None
      end
  | letbox r t u =>
      match infer G t with
      | Some (TBox r' A) =>
          if gr_eq_dec r r' then infer (A :: G) u else None
      | _ => None
      end
  end.

Theorem infer_sound G t A : infer G t = Some A -> has_type G t A.
Proof.
  revert G A.
  induction t as [x | r A0 t IH | t IHt r u IHu | | r t IH | r t IHt u IHu];
    intros G A H; simpl in H.
  - now constructor.
  - destruct (infer (A0 :: G) t) as [B|] eqn:E; [|discriminate].
    injection H as <-. constructor. now apply IH.
  - destruct (infer G t) as [[| r' A1 B | ]|] eqn:Et; try discriminate.
    destruct (infer G u) as [A'|] eqn:Eu; try discriminate.
    destruct (gr_eq_dec r r') as [<-|]; [|discriminate].
    destruct (ty_eq_dec A1 A') as [<-|]; [|discriminate].
    injection H as <-. econstructor; [apply IHt | apply IHu]; eassumption.
  - injection H as <-. constructor.
  - destruct (infer G t) as [A1|] eqn:E; [|discriminate].
    injection H as <-. constructor. now apply IH.
  - destruct (infer G t) as [[| | r' A1]|] eqn:Et; try discriminate.
    destruct (gr_eq_dec r r') as [<-|]; [|discriminate].
    econstructor; [apply IHt; eassumption | apply IHu, H].
Qed.

Theorem infer_complete G t A : has_type G t A -> infer G t = Some A.
Proof.
  induction 1 as [G x A Hx | G r A B t Ht IH | G r A B t u Ht IHt Hu IHu
                 | G | G r A t Ht IH | G r A C t u Ht IHt Hu IHu]; simpl.
  - exact Hx.
  - now rewrite IH.
  - rewrite IHt, IHu. destruct (gr_eq_dec r r); [| congruence].
    now destruct (ty_eq_dec A A).
  - reflexivity.
  - now rewrite IH.
  - rewrite IHt. now destruct (gr_eq_dec r r).
Qed.

(** * The checker *)

Definition check (gs : list R) G t A : bool :=
  match infer G t with
  | Some B => if ty_eq_dec B A then true else false
  | None => false
  end &&
  uok gle_dec t &&
  forallb (fun y => if gle_dec (vof gs y) (uvec t y) then true else false)
    (seq 0 (length gs)).

Theorem check_correct gs G t A :
  length gs = length G ->
  check gs G t A = true <-> has_type G t A /\ usage (vof gs) t.
Proof.
  intros Hlen. unfold check. rewrite (usage_inference gle_dec), !andb_true_iff.
  rewrite forallb_forall. split.
  - intros [[Hty Ho] Hle].
    destruct (infer G t) as [B|] eqn:E; [|discriminate].
    destruct (ty_eq_dec B A) as [<-|]; [|discriminate].
    assert (HA : has_type G t B) by now apply infer_sound.
    split; [exact HA | split; [exact Ho |]]. intros y.
    destruct (Nat.ltb_spec y (length gs)) as [Hy | Hy].
    + specialize (Hle y). destruct (gle_dec (vof gs y) (uvec t y));
        [assumption |].
      discriminate Hle. apply in_seq. lia.
    + unfold vof. rewrite nth_overflow by exact Hy.
      rewrite (uvec_scoped _ _ _ HA) by lia. apply le_refl.
  - intros [HA [Ho Hle]]. rewrite (infer_complete _ _ _ HA).
    destruct (ty_eq_dec A A) as [_|]; [| congruence].
    split; [split; [reflexivity | exact Ho] |]. intros y _.
    destruct (gle_dec (vof gs y) (uvec t y)) as [| Hn];
      [reflexivity | exfalso; apply Hn, Hle].
Qed.

Theorem check_dec gs G t A :
  length gs = length G ->
  {has_type G t A /\ usage (vof gs) t} +
  {~ (has_type G t A /\ usage (vof gs) t)}.
Proof.
  intros Hlen. destruct (check gs G t A) eqn:E.
  - left. now apply (check_correct gs G t A Hlen).
  - right. intros H. apply (check_correct gs G t A Hlen) in H. congruence.
Defined. (* computes: a decider, run by reduction *)

End Checker.

(** * The instances *)

Definition lin_eq_dec (a b : lin) : {a = b} + {a <> b}.
Proof. decide equality. Defined. (* computes: a decider, run by reduction *)

Definition linear_le_dec (a b : linear) : {gle a b} + {~ gle a b}.
Proof.
  change ({lin_le a b} + {~ lin_le a b}). unfold lin_le.
  destruct (lin_eq_dec a Many); [left; now left |].
  destruct (lin_eq_dec a b); [left; now right |].
  right. tauto.
Defined. (* computes: a decider, run by reduction *)

Definition affine_le_dec (a b : affine) : {gle a b} + {~ gle a b}.
Proof.
  change ({aff_le a b} + {~ aff_le a b}). unfold aff_le.
  destruct (lin_eq_dec a Many); [left; now left |].
  destruct (lin_eq_dec a b); [left; now right; left |].
  destruct (lin_eq_dec a One), (lin_eq_dec b Zero);
    [left; now right; right | right; tauto ..].
Defined. (* computes: a decider, run by reduction *)

Definition counting_le_dec (a b : counting) : {gle a b} + {~ gle a b} :=
  Nat.eq_dec a b.

(** * Examples, at the linear, affine and counting grades *)

(** [dup] of `Graded/Typing.v` is closed, uses its argument once and
    the box's contents any number of times. *)
Example dup_checks :
  @check linear lin_eq_dec linear_le_dec [] [] dup
    (TArr one (TBox many TUnit) TUnit) = true.
Proof. reflexivity. Qed.

(** Discarding an argument declared once is rejected at the linear
    grades and accepted at the affine ones. *)
Example discard_rejected :
  @check linear lin_eq_dec linear_le_dec [] [] (lam one TUnit unit)
    (TArr one TUnit TUnit) = false.
Proof. reflexivity. Qed.

Example discard_accepted :
  @check affine lin_eq_dec affine_le_dec [] [] (lam one_aff TUnit unit)
    (TArr one_aff TUnit TUnit) = true.
Proof. reflexivity. Qed.

(** At the counting grades a variable is used exactly as often as its
    grade says: boxing an argument at grade 2 uses it twice, so the
    abstraction must declare 2, and declaring 3 is rejected. *)
Definition two : counting := 2.
Definition three : counting := 3.

Example count_exact_accepted :
  @check counting Nat.eq_dec counting_le_dec []
    [] (lam two TUnit (box two (var 0)))
    (TArr two TUnit (TBox two TUnit)) = true.
Proof. reflexivity. Qed.

Example count_inexact_rejected :
  @check counting Nat.eq_dec counting_le_dec []
    [] (lam three TUnit (box two (var 0)))
    (TArr three TUnit (TBox two TUnit)) = false.
Proof. reflexivity. Qed.
