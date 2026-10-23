(** A fixture file.

    Source: Written here.

    System: STLC. Layer: specification.
    Dependencies: every file in LibSteps, Stdlib.

    License: MIT. *)

From Loquat.LibSteps Require Import Steps.

Definition ty := step.

Lemma ty_eq : ty = 0.
Proof. reflexivity. Defined. (* used by computation *)
