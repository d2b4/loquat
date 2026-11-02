(** Equality of C4's syntax decided: types and terms, with
    CartesianInterval's deciders of dimension terms and cofibrations.
    C4-SNe's decision of judgmental equality
    (CartesianUniverses_SNe.Decision) compares normal forms with these.

    Source: Written here, following C3's SyntaxDec.v (CartesianCircle),
    with the universes and their codes.

    System: CartesianUniverses. Layer: syntax.
    Dependencies: CartesianUniverses.Syntax, CartesianInterval.SyntaxDec,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.CartesianInterval Require Export SyntaxDec.
From Loquat.CartesianUniverses Require Import Syntax.

Fixpoint ty_dec (A B : ty) {struct A} : {A = B} + {A <> B}
with tm_dec (t u : tm) {struct t} : {t = u} + {t <> u}.
Proof.
  - decide equality; first [apply Nat.eq_dec | apply cof_dec | apply tm_dec].
  - decide equality; first [apply Nat.eq_dec | apply dim_dec | apply cof_dec].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

Example ty_dec_levels : exists H, ty_dec (TU 0) (TU 1) = right H.
Proof. eexists; reflexivity. Qed.

Example tm_dec_codes :
  exists H, tm_dec (cpath (cbool 0) ttrue ttrue) (cpath (cbool 0) ttrue tfalse) = right H.
Proof. eexists; reflexivity. Qed.
