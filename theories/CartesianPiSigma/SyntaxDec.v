(** Equality of C1c's syntax decided: types and terms, with
    CartesianInterval's deciders of dimension terms and cofibrations.
    C1c's decision of judgmental equality (Decision.v) compares normal
    forms with these.

    Source: Written here, following C1b's SyntaxDec.v (CartesianPaths).

    System: CartesianPiSigma. Layer: syntax.
    Dependencies: CartesianPiSigma.Syntax, CartesianInterval.SyntaxDec,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.CartesianInterval Require Export SyntaxDec.
From Loquat.CartesianPiSigma Require Import Syntax.

Fixpoint ty_dec (A B : ty) {struct A} : {A = B} + {A <> B}
with tm_dec (t u : tm) {struct t} : {t = u} + {t <> u}.
Proof.
  - decide equality.
  - decide equality; first [apply Nat.eq_dec | apply dim_dec | apply cof_dec].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

Example ty_dec_differ : exists H, ty_dec (TPi TBool TBool) (TSigma TBool TBool) = right H.
Proof. eexists; reflexivity. Qed.
