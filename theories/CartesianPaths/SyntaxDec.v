(** Equality of C1b's syntax decided: dimension terms, cofibrations,
    types and terms. Both C1b's decision of judgmental equality
    (Decision.v) and C1b-SNe's compare normal forms with these.

    Source: Written here.

    System: CartesianPaths. Layer: syntax.
    Dependencies: CartesianPaths.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.CartesianPaths Require Import Syntax.

Definition dim_dec (r s : dim) : {r = s} + {r <> s}.
Proof. decide equality; apply Nat.eq_dec. Defined. (* computes: a decider, run by reduction *)

Definition cof_dec (a b : cof) : {a = b} + {a <> b}.
Proof. decide equality; apply dim_dec. Defined. (* computes: a decider, run by reduction *)

Fixpoint ty_dec (A B : ty) {struct A} : {A = B} + {A <> B}
with tm_dec (t u : tm) {struct t} : {t = u} + {t <> u}.
Proof.
  - decide equality.
  - decide equality; first [apply Nat.eq_dec | apply dim_dec | apply cof_dec].
Defined. (* computes: a decider, run by reduction *)
