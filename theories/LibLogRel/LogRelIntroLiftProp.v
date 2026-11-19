(** Reducible lifts of codes in the Prop-valued logical relations of
    D3 and D5, generic over the terms and over the relation: the lift
    of reducibly equal codes of [U j] is reducibly equal at [U (S j)],
    at any level above that universe. The relation's introduction at a
    universe from its codes' lifts and their decodings, the lifts and
    decodings it gives back are hypotheses, which each system proves of
    its own relation, and its cumulativity is read from the class
    RedRelPER (LogRelPropLaws.v).

    Source: Written here. The universe's term relation records the
    lifts of its codes (LogRelUniverseProp.v), so the lift of related
    codes is related by it and by cumulativity. Moved here from D3's
    LogicalRelation/Introductions/Lift.v and its copy in MLTTTarget
    (since 2026-11-19 the section Lift of the Universe.v beside each),
    with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments LogRelUniverseProp
  LogRelPropLaws.
From Loquat.LibLogRel.Syntax Require Import Lifts.

Section IntroLiftProp.
  Context {term : Set} {U : nat -> term} {isCode : term -> Set} {El : term -> term}
    {Lift : HasLift term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Local Notation UCodeEq := (LogRelUniverseProp.UCodeEq (U := U) (isCode := isCode)).

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The relation at a universe: introduced from the codes' lifts and
      the decodings of the lifts, and giving them back. *)
  Hypothesis U_intro : forall {l Γ j a b}, j < l ->
    (forall n, UCodeEq (n + j) Γ (lifts n a) (lifts n b)) ->
    (forall n m, RedTyEq j Γ (El (lifts n a)) (El (lifts m b))) ->
    RedTmEq l Γ a b (U j) (U j).
  Hypothesis U_code : forall {l Γ j a b} n, RedTmEq l Γ a b (U j) (U j) ->
    UCodeEq (n + j) Γ (lifts n a) (lifts n b).
  Hypothesis U_El_lifts : forall {l Γ j a b} n m, RedTmEq l Γ a b (U j) (U j) ->
    RedTyEq j Γ (El (lifts n a)) (El (lifts m b)).
  Context {RP : RedRelPER RedTyEq RedTmEq}.

  Theorem RedTmEq_cLift_prop {l l' Γ j a a'} :
    S j < l' -> RedTmEq l Γ a a' (U j) (U j) ->
    RedTmEq l' Γ (Lift a) (Lift a') (U (S j)) (U (S j)).
  Proof.
    intros hj h; apply (U_intro hj).
    - intros n; rewrite !lifts_Lift, Nat.add_succ_r.
      exact (U_code (S n) h).
    - intros n m; rewrite !lifts_Lift.
      exact (rr_ty_cumu (Nat.le_succ_diag_r j) (U_El_lifts (S n) (S m) h)).
  Qed.

End IntroLiftProp.
