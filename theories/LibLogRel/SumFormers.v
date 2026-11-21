(** Classes naming the unit type, the booleans and binary sums of a
    system, their constructors, eliminators and codes, as TermFormers.v
    and LevelFormers.v name the other formers.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq.

    System: LibLogRel. Layer: syntax.

    License: MIT. *)

Class HasUnit (term : Set) := hasUnit : term.
Class HasTt (term : Set) := hasTt : term.
Class HasBool (term : Set) := hasBool : term.
Class HasTrue (term : Set) := hasTrue : term.
Class HasFalse (term : Set) := hasFalse : term.
Class HasBoolElim (term : Set) := hasBoolElim : term -> term -> term -> term -> term.
Class HasSum (term : Set) := hasSum : term -> term -> term.
Class HasInl (term : Set) := hasInl : term -> term -> term -> term.
Class HasInr (term : Set) := hasInr : term -> term -> term -> term.
Class HasSumElim (term : Set) := hasSumElim : term -> term -> term -> term -> term -> term -> term.
Class HasCUnit (term : Set) := hasCUnit : nat -> term.
Class HasCBool (term : Set) := hasCBool : nat -> term.
Class HasCSum (term : Set) := hasCSum : term -> term -> term.
