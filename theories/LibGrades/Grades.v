(** Preordered semirings of grades and grade vectors, shared by the
    graded systems: Graded instantiates the record with its linear,
    affine and counting grades, and Fuzz with its sensitivities.

    Source: Written here, following the grade structures of McBride (I
    Got Plenty o' Nuttin', in A List of Successes That Can Change the
    World, LNCS 9600, 2016, the author's copy: the rig of Definition 1,
    p. 3, and the order of §12, p. 21), Atkey (Syntax and Semantics of
    Quantitative Type Theory, LICS 2018, the author's copy: §2.1.1,
    p. 2) and Orchard, Liepelt and Eades (Quantitative Program Reasoning
    with Graded Modal Types, PACMPL 3 (ICFP), 2019, article 110: the
    resource algebras of §4.2, p. 110:10). The record is none of the
    three: it has a one, which McBride's rig need not have; it asks
    neither the positivity nor the zero-product property of Atkey's
    semirings; its operations are total, where Orchard et al.'s may be
    partial; and its order is a preorder under which addition and
    multiplication are monotone, as McBride's §12 and Orchard et al.'s
    §4.2 ask, without McBride's factorization and splitting. Moved on
    2026-10-20 from `Graded/Semiring.v`, whose vectors Fuzz had
    restated, with the laws [add_zero_r] and [add_swap] that Graded's
    usage substitution and Fuzz's metric had each proved, and with the
    monotonicity of the order under sums, scaling and [vcons] that
    NumFuzz stated until 2026-10-20. The order reads [r ≤ s] as "a
    variable declared [r] may be used as [s] says" in Graded, the
    direction of the subsumption rule of `graded-type-theory` (Fig. 4)
    and the reverse of McBride's §12 and of Orchard et al.'s rule ⊑
    (§4.3.5, p. 110:18), where the smaller grade is the use; and as
    "sensitivity [r] is at most [s]" in Fuzz, their direction.

    System: LibGrades. Layer: specification.

    License: MIT. *)

From Stdlib Require Import Arith List.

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

(** Two laws that follow from the fields. *)
Section Laws.
Context {R : semiring}.

Lemma add_zero_r (a : R) : gadd a gzero = a.
Proof. rewrite add_comm. apply add_zero_l. Qed.

Lemma add_swap (a b c e : R) :
  gadd (gadd a b) (gadd c e) = gadd (gadd a c) (gadd b e).
Proof.
  rewrite <- !add_assoc. f_equal. rewrite !add_assoc. f_equal.
  apply add_comm.
Qed.

End Laws.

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

Lemma vle_vadd g g' d d' : vle g g' -> vle d d' -> vle (vadd g d) (vadd g' d').
Proof. intros H1 H2 y. apply add_mono; [apply H1 | apply H2]. Qed.

Lemma vle_vscale r g g' : vle g g' -> vle (vscale r g) (vscale r g').
Proof. intros H y. apply mul_mono; [apply le_refl | apply H]. Qed.

Lemma vle_vcons r g g' : vle g g' -> vle (vcons r g) (vcons r g').
Proof. intros H [|y]; [apply le_refl | apply H]. Qed.

(** The vector of the variables under a binder. *)
Definition vtail (g : vec) : vec := fun y => g (S y).

(** A list of grades, one for each variable of a context, read as a
    vector that is [gzero] past its end. *)
Definition vof (gs : list R) : vec := fun y => nth y gs gzero.

End Vectors.
