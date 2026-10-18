(** Preordered semirings of grades, grade vectors, and three instances:
    linear (none, one, many), affine, and exact counting.

    Source: Written here, following the grade structures of McBride (I
    Got Plenty o' Nuttin', in A List of Successes That Can Change the
    World, LNCS 9600, 2016), Atkey (Syntax and Semantics of
    Quantitative Type Theory, LICS 2018) and Orchard, Liepelt and Eades
    (Quantitative Program Reasoning with Graded Modal Types, ICFP 2019).
    The order reads [r ≤ s] as "a variable declared [r] may be used as
    [s] says".

    System: Graded. Layer: specification.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.

(** * Preordered semirings *)

Record semiring : Type := {
  gr :> Type;
  gzero : gr;
  gone : gr;
  gadd : gr -> gr -> gr;
  gmul : gr -> gr -> gr;
  gle : gr -> gr -> Prop;
  add_assoc : forall a b c, gadd a (gadd b c) = gadd (gadd a b) c;
  add_comm : forall a b, gadd a b = gadd b a;
  add_zero_l : forall a, gadd gzero a = a;
  mul_assoc : forall a b c, gmul a (gmul b c) = gmul (gmul a b) c;
  mul_one_l : forall a, gmul gone a = a;
  mul_one_r : forall a, gmul a gone = a;
  mul_zero_l : forall a, gmul gzero a = gzero;
  mul_zero_r : forall a, gmul a gzero = gzero;
  mul_add_l : forall a b c, gmul a (gadd b c) = gadd (gmul a b) (gmul a c);
  mul_add_r : forall a b c, gmul (gadd a b) c = gadd (gmul a c) (gmul b c);
  le_refl : forall a, gle a a;
  le_trans : forall a b c, gle a b -> gle b c -> gle a c;
  add_mono : forall a b c d, gle a b -> gle c d -> gle (gadd a c) (gadd b d);
  mul_mono : forall a b c d, gle a b -> gle c d -> gle (gmul a c) (gmul b d)
}.

Arguments gzero {R} : rename.
Arguments gone {R} : rename.
Arguments gadd {R} : rename.
Arguments gmul {R} : rename.
Arguments gle {R} : rename.

(** * Grade vectors *)

(** A grade vector gives a grade to every de Bruijn index; indices
    outside a context get [gzero]. As functions, vectors need no
    length. *)
Section Vectors.
Context {R : semiring}.

Definition vec : Type := nat -> R.

Definition vzero : vec := fun _ => gzero.
Definition vunit (x : nat) : vec :=
  fun y => if y =? x then gone else gzero.
Definition vadd (g d : vec) : vec := fun y => gadd (g y) (d y).
Definition vscale (r : R) (g : vec) : vec := fun y => gmul r (g y).
Definition vcons (r : R) (g : vec) : vec :=
  fun y => match y with 0 => r | S y => g y end.

(** Pointwise order. *)
Definition vle (g d : vec) : Prop := forall y, gle (g y) (d y).

Lemma vle_refl g : vle g g.
Proof. intros y. apply le_refl. Qed.

Lemma vle_trans g d e : vle g d -> vle d e -> vle g e.
Proof. intros H1 H2 y. eapply le_trans; eauto. Qed.

Lemma vle_eq g d : (forall y, g y = d y) -> vle g d.
Proof. intros H y. rewrite H. apply le_refl. Qed.

End Vectors.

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
Defined.

Definition affine : semiring.
Proof.
  refine {| gr := lin; gzero := Zero; gone := One; gadd := lin_add;
            gmul := lin_mul; gle := aff_le |}; intros; lin_cases.
Defined.

(** Exact counting: a variable graded [n] is used exactly [n] times. *)
Definition counting : semiring.
Proof.
  refine {| gr := nat; gzero := 0; gone := 1; gadd := Nat.add;
            gmul := Nat.mul; gle := eq |}; intros;
    subst; auto with arith; try ring; congruence.
Defined.
