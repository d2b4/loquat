(** D4's T2 (item 7 of the owner's decision of 2026-11-20 on D4's and
    D5's Cons, docs/process/decisions-archive.md): for every [n], if no
    term of D5 has the empty type in D5's [lem_axioms (S n)], no term of
    D4 has it in D4's [axioms n]. D4 cannot state excluded middle, so
    the hypothesis stays D5's, as the decision says; the embedding
    carries a term of D4 into D5's [axioms n], where D5's T2 applies.
    And D4's T1 from D5's (item 2 of the same decision): if no term of
    D5 has the empty type in [ua_axioms n], no term of D4 has it in
    D4's, the embedding carrying one into the other.

    Source: Written here, following the owner's decision of 2026-11-20
    on D4's and D5's Cons, items 2 and 7
    (docs/process/decisions-archive.md), which give the statements.

    System: MLTTUnivalence_to_MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTUniverses Require DeclarativeTyping.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeInstances
  Axioms ExcludedMiddle ExcludedMiddleCons.
From Loquat.MLTTUnivalence_to_MLTTTarget Require Import Syntax Typing.

Import DeclarativeTypingData.

Module D3T := Loquat.MLTTUniverses.DeclarativeTyping.

(** D4's typing is D3's, [D3T.TypingDecl Γ A t] for [t : A] in [Γ]. *)
Theorem no_empty_d4_axioms_of_lem_axioms n :
  (forall t, [lem_axioms (S n) |-[de] t : tEmpty] -> False) ->
  forall t : D3.term, D3T.TypingDecl (D4A.axioms n) D3.tEmpty t -> False.
Proof.
  intros H t Ht.
  apply (no_empty_axioms_of_lem_axioms n H (tr t)).
  rewrite <- tr_axioms.
  destruct tr_typing as (_ & _ & htm & _).
  exact (htm _ _ _ Ht).
Qed.

(** D4's T1 from D5's: if no term of D5 has the empty type in D5's
    [ua_axioms n], no term of D4 has it in D4's. *)
Theorem no_empty_d4_ua_axioms_of_d5 n :
  (forall t, [ua_axioms n |-[de] t : tEmpty] -> False) ->
  forall t : D3.term, D3T.TypingDecl (D4A.ua_axioms n) D3.tEmpty t -> False.
Proof.
  intros H t Ht.
  apply (H (tr t)).
  rewrite <- tr_ua_axioms.
  destruct tr_typing as (_ & _ & htm & _).
  exact (htm _ _ _ Ht).
Qed.
