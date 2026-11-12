(** Three instances of the preordered semirings of grades of
    `LibGrades/Grades.v`, which this file exports: linear (none, one,
    many), affine, and exact counting.

    Source: Written here. The linear grades are the none-one-tons of
    McBride (I Got Plenty o' Nuttin', in A List of Successes That Can
    Change the World, LNCS 9600, 2016, the author's copy: Definition 2,
    p. 3), whose tables [lin_add] and [lin_mul] are, and the
    zero-one-many semiring of Atkey (Syntax and Semantics of
    Quantitative Type Theory, LICS 2018, the author's copy: §2.1.1,
    p. 2). Neither gives them an order, and McBride's §12 (p. 21) names
    affine typing as a use of an order without giving one: the linear
    and affine orders are written here. Exact counting is the natural
    numbers semiring of Atkey's §2.1.1 with the discrete order of the
    exact usage of Orchard, Liepelt and Eades (Quantitative Program
    Reasoning with Graded Modal Types, PACMPL 3 (ICFP), 2019,
    article 110: Definition 4.1, p. 110:11). The record and the grade
    vectors moved to `LibGrades/Grades.v` on 2026-10-20.

    System: Graded. Layer: specification.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.LibGrades Require Export Grades.

(** * Instances *)

(** The grades of linear typing: unused, used once, used any number of
    times. [Many] may stand for any use, so it is below the other two
    in the order. *)
Inductive lin : Type := Zero | One | Many.

Definition lin_add (a b : lin) : lin :=
  match a, b with
  | Zero, b => b
  | a, Zero => a
  | _, _ => Many
  end.

Definition lin_mul (a b : lin) : lin :=
  match a, b with
  | Zero, _ | _, Zero => Zero
  | One, b => b
  | a, One => a
  | Many, Many => Many
  end.

Definition lin_le (a b : lin) : Prop := a = Many \/ a = b.

(** In the affine order an unused variable may also be declared once. *)
Definition aff_le (a b : lin) : Prop :=
  a = Many \/ a = b \/ (a = One /\ b = Zero).

Ltac lin_cases :=
  repeat match goal with a : lin |- _ => destruct a end;
  unfold lin_le, aff_le in *; simpl in *;
  intuition (try discriminate; auto).

Definition linear : semiring.
Proof.
  refine {| gr := lin; gzero := Zero; gone := One; gadd := lin_add;
            gmul := lin_mul; gle := lin_le |}; intros; lin_cases.
Defined. (* data: a semiring, whose operations compute *)

Definition affine : semiring.
Proof.
  refine {| gr := lin; gzero := Zero; gone := One; gadd := lin_add;
            gmul := lin_mul; gle := aff_le |}; intros; lin_cases.
Defined. (* data: a semiring, whose operations compute *)

(** Exact counting: a variable graded [n] is used exactly [n] times. *)
Definition counting : semiring.
Proof.
  refine {| gr := nat; gzero := 0; gone := 1; gadd := Nat.add;
            gmul := Nat.mul; gle := eq |}; intros;
    subst; auto with arith; try ring; congruence.
Defined. (* data: a semiring, whose operations compute *)
