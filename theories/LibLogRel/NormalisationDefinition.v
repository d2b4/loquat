(** Weak-head normalising terms of the systems built from LogRel-Coq,
    generic over the terms: terms that reduce to a weak-head normal
    form, for a reduction and a predicate of weak-head normal forms
    given as implicit arguments. Each system's
    TypingProperties/NormalisationDefinition.v names the record for its
    terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationDefinition.v at commit
    9ca549d, the record normalising. Moved here from the copies of that
    file in MLTT, MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made
    a parameter and the reduction and normal forms made implicit
    arguments.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: none.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

Section Normalising.

  Context {term : Set} {red : term -> term -> Set} {whnf : term -> Set}.

  Record normalising (t : term) := {
    norm_val : term;
    norm_red : red t norm_val;
    norm_whnf : whnf norm_val;
  }.

End Normalising.
