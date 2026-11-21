(** Classes naming the codes of a system whose universes are a
    hierarchy à la Tarski, as TermFormers.v names the other formers:
    the code of a universe, of the natural numbers, of the empty type,
    of Π, Σ and identity types. The universes, decodings and lifts are
    TermFormers.v's [HasSort], [HasEl] and [HasLift].

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq.

    System: LibLogRel. Layer: syntax.

    License: MIT. *)

Class HasCU (term : Set) := hasCU : nat -> nat -> term.
Class HasCNat (term : Set) := hasCNat : nat -> term.
Class HasCEmpty (term : Set) := hasCEmpty : nat -> term.
Class HasCProd (term : Set) := hasCProd : term -> term -> term.
Class HasCSig (term : Set) := hasCSig : term -> term -> term.
Class HasCId (term : Set) := hasCId : term -> term -> term -> term.
