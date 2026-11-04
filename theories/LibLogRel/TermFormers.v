(** Classes naming the term formers of a system, so that a definition
    generic over the terms finds them by instance resolution. Each
    class is a definition, not a record: a system's instance is a
    [Hint Extern] that gives the former itself, so that an elaborated
    term mentions the system's constructor (tProd), as an abbreviation
    would, and not a projection of an instance. A definition that takes
    its formers this way can be written with a universe instance in the
    systems, which an abbreviation cannot take.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq.

    System: LibLogRel. Layer: syntax.
    Dependencies: none.

    License: MIT. *)

Class HasU (term : Set) := hasU : term.
Class HasSort (term : Set) := hasSort : nat -> term.
Class HasIsType (term : Set) := hasIsType : term -> Set.
Class HasProd (term : Set) := hasProd : term -> term -> term.
Class HasLam (term : Set) := hasLam : term -> term -> term.
Class HasApp (term : Set) := hasApp : term -> term -> term.
Class HasNat (term : Set) := hasNat : term.
Class HasZero (term : Set) := hasZero : term.
Class HasSucc (term : Set) := hasSucc : term -> term.
Class HasEmpty (term : Set) := hasEmpty : term.
Class HasSig (term : Set) := hasSig : term -> term -> term.
Class HasPair (term : Set) := hasPair : term -> term -> term -> term -> term.
Class HasFst (term : Set) := hasFst : term -> term.
Class HasSnd (term : Set) := hasSnd : term -> term.
Class HasId (term : Set) := hasId : term -> term -> term -> term.
Class HasRefl (term : Set) := hasRefl : term -> term -> term.
Class HasRel (term : Set) := hasRel : nat -> term.
Class HasNatElim (term : Set) := hasNatElim : term -> term -> term -> term -> term.
Class HasEmptyElim (term : Set) := hasEmptyElim : term -> term -> term.
Class HasIdElim (term : Set) :=
  hasIdElim : term -> term -> term -> term -> term -> term -> term.
Class HasEl (term : Set) := hasEl : term -> term.
Class HasLift (term : Set) := hasLift : term -> term.
