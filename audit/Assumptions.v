(** The headline theorems of every system, each checked for axioms.

    Source: Original.

    System: audit. Layer: audit.
    Dependencies: every system's headline files.

    License: MIT. *)

(** [scripts/check_assumptions.sh] compiles this file and fails unless
    every [Print Assumptions] below prints "Closed under the global
    context". Add a system's headline theorems here when they land. *)

(** * STLC *)

From Loquat.STLC Require Safety Determinism Normalization Canonicity.

Print Assumptions Loquat.STLC.Safety.preservation.
Print Assumptions Loquat.STLC.Safety.progress.
Print Assumptions Loquat.STLC.Safety.type_safety.
Print Assumptions Loquat.STLC.Determinism.step_deterministic.
Print Assumptions Loquat.STLC.Normalization.normalization.
Print Assumptions Loquat.STLC.Canonicity.canonicity.
Print Assumptions Loquat.STLC.Canonicity.canonicity_arr.
