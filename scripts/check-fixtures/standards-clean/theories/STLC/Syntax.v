(** A fixture file.

    Source: Adapted from a fixture development at commit
    1234567abcdef.

    System: STLC. Layer: specification.

    License: MIT. *)

From Loquat.LibSteps Require Import
  Steps.
From Coq Require Import
  Axioms Parameters.

Definition ty := step.

Lemma ty_eq : ty = 0.
Proof. reflexivity. Defined. (* used by computation *)
