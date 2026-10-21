(** Pairs and dependent pairs with primitive projections, and partial
    equivalence relations indexed over another one, with their packed
    forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Utils.v at commit 9ca549d, its last part.

    System: LibLogRel. Layer: specification.
    Dependencies: Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.

Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Primitive Projections.

(** Pairs and dependent pairs with primitive projections *)

#[projections(primitive)]
Record nprod {A B : Type} := npair { nfst : A ; nsnd : B }.
Arguments nprod : clear implicits.
Arguments npair {_ _} _ _.
Notation "x <&> y" := (nprod x y) (at level 80, right associativity).
Notation "'(&' x , .. , y , z )" := (npair x .. (npair y z) ..) : core_scope.

#[projections(primitive)]
Record sum {A : Type} {B : A -> Type} :=
  dpair { dfst : A ; dsnd : B dfst }.
Arguments sum : clear implicits.
Arguments dpair {_ _} _ _.

Notation "'∑&' x .. y , p" := (sum _ (fun x => .. (sum _ (fun y => p%type)) ..))
  (at level 200, x binder, right associativity,
   format "'[' '∑&'  '/  ' x  ..  y ,  '/  ' p ']'")
  : type_scope.
Notation "'(&' x ; .. ; y ; z )" := (dpair x .. (dpair y z) ..) : core_scope.

(** Indexed partial-equivalence relation (IPER) over a PER *)

Class IPER {A : Type} {R} `{PER A R} {B : A -> Type}
  {S : forall {a1 a2} (a12 : R a1 a2), B a1 -> B a2 -> Type} := {
  isym : forall {a1 a2 : A} {a12 : R a1 a2} {b1 b2}, S a12 b1 b2 -> S (symmetry a12) b2 b1 ;
  itrans : forall {a1 a2 a3 : A} {a12 : R a1 a2} {a23: R a2 a3}
      {b1 b2 b3} (b12 : S a12 b1 b2) (b23 : S a23 b2 b3),
      S (transitivity a12 a23) b1 b3 ;
}.
Arguments IPER {_} _ {_}.

Section PackedIPER.
  Context {A : Type} {R} `{PER A R} {B S} `{IPER A R B S}.
  Arguments S {_ _}.

  Definition packed_iper : crelation (∑& a : A, B a) :=
    fun p q => ∑& (w : R (dfst p) (dfst q)), S w (dsnd p) (dsnd q).

  Definition mk_packed_iper p q (w : R (dfst p) (dfst q)) :
    S w (dsnd p) (dsnd q) -> packed_iper p q :=
    dpair w.

  Definition packed_iper_per : PER packed_iper.
  Proof.
    constructor; red.
    - intros ?? w; exists (symmetry w.(dfst)); apply isym; exact (w.(dsnd)).
    - intros ??? w w' ; exists (transitivity w.(dfst) w'.(dfst)).
      eapply itrans ; [exact w.(dsnd) | exact w'.(dsnd)].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)
End PackedIPER.

(* Special case where the family B is constant
  CIPER := Constant Indexed PER*)
Section PackedCIPER.
  Context {A : Type} {R} `{PER A R} {B S} `{IPER A R (fun _ => B) S}.
  Arguments S {_ _}.

  Definition packed_ciper : crelation (A <&> B) :=
    fun p q => ∑& (w : R (nfst p) (nfst q)), S w (nsnd p) (nsnd q).

  Definition mk_packed_ciper p q (w : R (nfst p) (nfst q)) :
    S w (nsnd p) (nsnd q) -> packed_ciper p q :=
    dpair w.

  Definition packed_ciper_per : PER packed_ciper.
  Proof.
    constructor; red.
    - intros ?? w; exists (symmetry w.(dfst)); apply isym; exact (w.(dsnd)).
    - intros ??? w w' ; exists (transitivity w.(dfst) w'.(dfst)).
      eapply itrans ; [exact w.(dsnd) | exact w'.(dsnd)].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)
End PackedCIPER.

Arguments packed_ciper {_} _ {_} _.
