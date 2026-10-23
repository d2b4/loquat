(** Equality of C2's syntax decided: types and terms, with
    CartesianInterval's deciders of dimension terms and cofibrations.
    C2's decision of judgmental equality (Decision.v) compares normal
    forms with these.

    Source: Written here, following C1c's SyntaxDec.v
    (CartesianPiSigma), with Glue types and their terms.

    System: CartesianGlue. Layer: syntax.
    Dependencies: CartesianGlue.Syntax, CartesianInterval.SyntaxDec,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.CartesianInterval Require Export SyntaxDec.
From Loquat.CartesianGlue Require Import Syntax.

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
