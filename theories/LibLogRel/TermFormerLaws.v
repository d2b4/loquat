(** Laws of the term formers that a proof generic over the terms cannot
    get by inversion or injection, since the formers are variables
    there: no neutral is zero, a successor or reflexivity, zero is not a
    successor, and successor and reflexivity are injective. Each system
    built from LogRel-Coq that has natural numbers and identity types
    gives an instance, proved by inversion on its terms.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq; the laws are the inversions that the proof of
    transitivity in LogRel-Coq's theories/LogicalRelation/Transitivity.v
    at commit 9ca549d performs on concrete terms.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.

Class TermFormerLaws {term : Set} (whne : term -> Type)
  `{Zero : HasZero term} `{Succ : HasSucc term} `{Refl : HasRefl term} := {
  whne_Zero : whne Zero -> False ;
  whne_Succ {n} : whne (Succ n) -> False ;
  whne_Refl {A x} : whne (Refl A x) -> False ;
  Zero_Succ {n} : @eq term Zero (Succ n) -> False ;
  Succ_inj {n n'} : @eq term (Succ n) (Succ n') -> n = n' ;
  Refl_inj {A A' x x'} : @eq term (Refl A x) (Refl A' x') -> (A = A') * (x = x') ;
}.
