(** Equality of C3's syntax decided: types and terms, with
    CartesianInterval's deciders of dimension terms and cofibrations.
    C3's decision of judgmental equality (Decision.v) compares normal
    forms with these.

    Source: Written here, following C2's SyntaxDec.v (CartesianGlue),
    with the circle, [base], [loop] and [s1ind].

    System: CartesianCircle. Layer: syntax.
    Dependencies: CartesianCircle.Syntax, CartesianInterval.SyntaxDec,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.CartesianInterval Require Export SyntaxDec.
From Loquat.CartesianCircle Require Import Syntax.

Fixpoint ty_dec (A B : ty) {struct A} : {A = B} + {A <> B}
with tm_dec (t u : tm) {struct t} : {t = u} + {t <> u}.
Proof.
  - decide equality; first [apply cof_dec | apply tm_dec].
  - decide equality; first [apply Nat.eq_dec | apply dim_dec | apply cof_dec].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

Example ty_dec_differ : exists H, ty_dec (TPi TBool TBool) (TSigma TBool TBool) = right H.
Proof. eexists; reflexivity. Qed.

Example tm_dec_glue : exists H, tm_dec (glue ctop ttrue ttrue) (glue ctop ttrue tfalse) = right H.
Proof. eexists; reflexivity. Qed.

Example tm_dec_loop : exists H, tm_dec (tloop (dvar 0)) (tloop (dvar 1)) = right H.
Proof. eexists; reflexivity. Qed.
