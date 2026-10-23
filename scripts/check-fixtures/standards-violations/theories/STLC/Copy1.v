(** A fixture file.

    Source: Written here.

    System: STLC. Layer: specification.
    Dependencies: LibSteps.Steps.

    License: MIT. *)

From Loquat.LibSteps Require Import Steps.

Definition copied := 0.

Lemma copied_eq : copied = 0.
Proof. reflexivity. Qed.
