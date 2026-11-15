(** Reducible equality in the Prop-valued logical relations of D3 and
    D5, generic over the terms and over the relation: the term relation
    of every derivation is reducible equality at its left type, and
    reducible equality is transported along reducibly convertible
    types. The relation's symmetry, transitivity, irrelevance on either
    side and closure under equivalent term relations are hypotheses,
    which each system proves of its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Irrelevance.v at commit 9ca549d, whose
    irrLRConv transports reducible equality along a conversion; here a
    consequence of irrelevance, symmetry and transitivity. Moved here
    from the copies of D3's LogicalRelation/Conversion.v in
    MLTTUniverses and MLTTTarget, with the terms and the relation made
    parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import LogRelPreludeProp.

Section ConversionProp.
  Context {term : Set}.

  (** The relation, at a level, between two types in a context, with
      its term relation. *)
  Variable LogRel : nat -> list term -> term -> term -> (term -> term -> Prop) -> Prop.

  Hypothesis LogRel_sym : forall {l Γ A B R},
    LogRel l Γ A B R -> LogRel l Γ B A (fun t u => R u t).
  Hypothesis LogRel_trans : forall {l l' Γ A B C R R'},
    LogRel l Γ A B R -> LogRel l' Γ B C R' ->
    LogRel l Γ A C R /\ (forall t u v, R t u -> R' u v -> R t v).
  Hypothesis LogRel_irrel : forall {l l' Γ A B B' R R'},
    LogRel l Γ A B R -> LogRel l' Γ A B' R' -> RelEquiv R R'.
  Hypothesis LogRel_irrel_right : forall {l l' Γ A A' B R R'},
    LogRel l Γ A B R -> LogRel l' Γ A' B R' -> RelEquiv R R'.
  Hypothesis LogRel_rel_equiv : forall {l Γ A B R R'},
    LogRel l Γ A B R -> RelEquiv R R' -> LogRel l Γ A B R'.

  (** Reducibly convertible types and reducibly equal terms, as the
      systems define them. *)
  Local Definition RedTyEq l Γ A B : Prop := exists R, LogRel l Γ A B R.
  Local Definition RedTmEq l Γ t u A : Prop := exists R, LogRel l Γ A A R /\ R t u.

  (** ** Term relations as reducible equality *)

  (** The term relation of a derivation is reducible equality at its
      left type. *)
  Lemma LogRel_RedTmEq_prop {l Γ A B R} :
    LogRel l Γ A B R -> RelEquiv R (fun t u => RedTmEq l Γ t u A).
  Proof.
    intros h t u; split.
    - intros hR; exists R; split; [|exact hR].
      exact (proj1 (LogRel_trans h (LogRel_sym h))).
    - intros [R' [h' hR']]; exact (proj1 (LogRel_irrel h' h t u) hR').
  Qed.

  Lemma RedTyEq_LogRel_prop {l Γ A B} :
    RedTyEq l Γ A B -> LogRel l Γ A B (fun t u => RedTmEq l Γ t u A).
  Proof. intros [R h]; exact (LogRel_rel_equiv h (LogRel_RedTmEq_prop h)). Qed.

  Lemma RedTyEq_refl_l_prop {l Γ A B} : RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Proof. intros [R h]; exists R; exact (proj1 (LogRel_trans h (LogRel_sym h))). Qed.

  (** ** Conversion *)

  (** Reducible equality at a type is reducible equality at every type
      reducibly convertible to it. *)
  Lemma RedTmEq_conv_prop {l l' Γ t u A B} :
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B -> RedTmEq l Γ t u A.
  Proof.
    intros [R h] [R' [h' hR']]; exists R; split.
    - exact (proj1 (LogRel_trans h (LogRel_sym h))).
    - exact (proj2 (LogRel_irrel_right h h' t u) hR').
  Qed.

  Lemma RedTmEq_refl_l_prop {l Γ t u A} : RedTmEq l Γ t u A -> RedTmEq l Γ t t A.
  Proof.
    intros [R [h hR]]; exists R; split; [exact h|].
    pose proof (proj1 (LogRel_irrel h (LogRel_sym h) t u) hR) as hR'.
    exact (proj2 (LogRel_trans h h) t u t hR hR').
  Qed.

End ConversionProp.
