(** D5's T1 (item 2 of the owner's decision of 2026-11-20 on D4's and
    D5's Cons, docs/process/decisions-archive.md): for every [n], no
    term of D5 has the empty type in [ua_axioms n], the context that
    assumes univalence alone up to the level [n]. A derivation of one
    translates into C5 (TranslationJ.v's [tr_judgments]); the C5
    substitution [ua_subst n] out of the empty context, which sends
    each variable to the closed term [ua_rid] (TranslationUa.v),
    carries the translated term into the empty context, where C5 has
    no term of the empty type (C5's [consistency_empty]).

    Source: Written here, following the owner's decision of 2026-11-20
    on D4's and D5's Cons, item 2 (docs/process/decisions-archive.md),
    which gives the statement and the route.

    System: MLTTTarget_to_CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeInstances Axioms.
From Loquat.CartesianTarget Require Typing Substitution ConsistencyEmpty.
From Loquat.MLTTTarget_to_CartesianTarget Require Import Translation
  TranslationJ TranslationUa.

Import DeclarativeTypingData.

(** No term of D5 has the empty type under univalence up to [n]. *)
Theorem no_empty_ua_axioms n t : [ua_axioms n |-[de] t : tEmpty] -> False.
Proof.
  intros Ht.
  destruct (tr_judgments nil) as (_ & _ & htm & _).
  destruct (htm _ _ _ Ht) as [_ Hc].
  destruct Substitution.judg_subst as (_ & _ & hs & _).
  apply (ConsistencyEmpty.consistency_empty
    (Loquat.CartesianTarget.Syntax.tm_subst (ua_subst n) (tr_tm t))).
  exact (hs _ _ _ _ Hc _ _ (ua_subst_ok n) (Typing.C_nil nil)).
Qed.
