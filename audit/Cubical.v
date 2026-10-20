(** The headline theorems of the cubical branch, each checked for
    axioms.

    Source: Written here.

    System: audit. Layer: audit.
    Dependencies: the headline files of the systems in section 7 of the
    system map.

    License: MIT. *)

(** [scripts/check_assumptions.sh] compiles every file in [audit/] and
    fails unless every [Print Assumptions] prints "Closed under the
    global context". This file holds the systems of section 7 of the
    map. *)

(** * CartesianInterval (C1a) *)

From Loquat.CartesianInterval Require Stability Semantics Decision.

Print Assumptions Loquat.CartesianInterval.Stability.entails_weaken.
Print Assumptions Loquat.CartesianInterval.Stability.entails_subst.
Print Assumptions Loquat.CartesianInterval.Stability.entails_cut.
Print Assumptions Loquat.CartesianInterval.Semantics.entails_sound.
Print Assumptions Loquat.CartesianInterval.Semantics.consistent.
Print Assumptions Loquat.CartesianInterval.Decision.decide_sound.
Print Assumptions Loquat.CartesianInterval.Decision.decide_complete.
Print Assumptions Loquat.CartesianInterval.Decision.entails_complete.
Print Assumptions Loquat.CartesianInterval.Decision.entails_dec.
