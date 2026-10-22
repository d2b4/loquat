(** Equality of C1b's syntax decided: types and terms, with
    CartesianInterval's deciders of dimension terms and cofibrations,
    which it exports. Both C1b's decision of judgmental equality
    (Decision.v) and C1b-SNe's compare normal forms with these.

    Source: Written here.

    System: CartesianPaths. Layer: syntax.
    Dependencies: CartesianPaths.Syntax, CartesianInterval.SyntaxDec,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.CartesianInterval Require Export SyntaxDec.
From Loquat.CartesianPaths Require Import Syntax.

Fixpoint ty_dec (A B : ty) {struct A} : {A = B} + {A <> B}
with tm_dec (t u : tm) {struct t} : {t = u} + {t <> u}.
Proof.
  - decide equality.
  - decide equality; first [apply Nat.eq_dec | apply dim_dec | apply cof_dec].
Defined. (* computes: a decider, run by reduction *)
