(** Equality of the Cartesian interval's syntax decided: dimension
    terms and cofibrations. The deciders of C1b's and C1c's syntax
    (their SyntaxDec.v) use these for the dimensions and cofibrations
    their terms carry.

    Source: Written here; moved from C1b's SyntaxDec.v (CartesianPaths).

    System: CartesianInterval. Layer: syntax.
    Dependencies: CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.CartesianInterval Require Import Syntax.

Definition dim_dec (r s : dim) : {r = s} + {r <> s}.
Proof. decide equality; apply Nat.eq_dec. Defined. (* computes: a decider, run by reduction *)

Definition cof_dec (a b : cof) : {a = b} + {a <> b}.
Proof. decide equality; apply dim_dec. Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

Example cof_dec_differ : exists H, cof_dec (ceq (dvar 0) d0) (ceq (dvar 0) d1) = right H.
Proof. eexists; reflexivity. Qed.
