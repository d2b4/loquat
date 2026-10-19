(** Examples of the judgments of D5 at unit, booleans and binary sums:
    well-formed types, typing, conversion with η for unit and the
    computation rules of the eliminators, untyped reduction, normal
    forms and neutral conversion, and the codes of the new formers with
    their decoding and lifts.

    Source: Written here, following the rules of MLTTTarget.DeclarativeTyping.

    System: MLTTTarget. Layer: specification.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances, Stdlib.

    License: MIT. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
Import DeclarativeTypingData.

(** * Types *)

Example wf_unit : [ ε |-[ de ] tUnit ].
Proof. repeat econstructor. Qed.

Example wf_bool : [ ε |-[ de ] tBool ].
Proof. repeat econstructor. Qed.

Example wf_sum : [ ε |-[ de ] tSum tNat tBool ].
Proof. repeat econstructor. Qed.

(** * Typing *)

Example ty_tt : [ ε |-[ de ] tTt : tUnit ].
Proof. repeat econstructor. Qed.

Example ty_true : [ ε |-[ de ] tTrue : tBool ].
Proof. repeat econstructor. Qed.

(** Negation, by the eliminator of booleans. *)
Example ty_not :
  [ ε |-[ de ] tLambda tBool (tBoolElim tBool tFalse tTrue (tRel 0))
      : arr tBool tBool ].
Proof.
  assert [ |-[ de ] ε ,, tBool ] by repeat econstructor.
  apply wfTermLam ; [repeat econstructor|].
  refine (wfTermBoolElim (P := tBool) _ _ _ _).
  - repeat econstructor.
  - now econstructor.
  - now econstructor.
  - refine (wfVar (decl := tBool) _ (in_here ε tBool)) ; tea.
Qed.

Example ty_inl : [ ε |-[ de ] tInl tNat tBool tZero : tSum tNat tBool ].
Proof. repeat econstructor. Qed.

(** Case analysis on a sum: false on the left, the boolean itself on the
    right. *)
Example ty_sum_elim :
  [ ε ,, tSum tNat tBool |-[ de ]
      tSumElim tNat tBool tBool tFalse (tRel 0) (tRel 0) : tBool ].
Proof.
  assert [ ε |-[ de ] tSum tNat tBool ] by apply wf_sum.
  assert [ |-[ de ] ε ,, tSum tNat tBool ] by repeat econstructor.
  refine (wfTermSumElim (A := tNat) (B := tBool) (P := tBool) _ _ _ _ _ _).
  1-4: now repeat econstructor.
  - refine (wfVar (decl := tBool) _ (in_here _ tBool)).
    repeat econstructor.
  - refine (wfVar (decl := tSum tNat tBool) _ (in_here ε (tSum tNat tBool))) ; tea.
Qed.

(** A type defined by cases on a boolean, through the codes of the
    lowest universe. *)
Example wf_large_elim :
  [ ε ,, tBool |-[ de ] tEl (tBoolElim (U 0) (cNat 0) (cUnit 0) (tRel 0)) ].
Proof.
  assert [ |-[ de ] ε ,, tBool ] by repeat econstructor.
  refine (wfTypeEl (l := 0) _).
  refine (wfTermBoolElim (P := U 0) _ _ _ _).
  - repeat econstructor.
  - now econstructor.
  - now econstructor.
  - refine (wfVar (decl := tBool) _ (in_here ε tBool)) ; tea.
Qed.

(** * Conversion *)

(** η for unit: a variable of unit is its only element. *)
Example conv_unit_eta : [ ε ,, tUnit |-[ de ] tRel 0 ≅ tTt : tUnit ].
Proof.
  assert [ |-[ de ] ε ,, tUnit ] by repeat econstructor.
  apply TermUnitEta.
  - refine (wfVar (decl := tUnit) _ (in_here ε tUnit)) ; tea.
  - now econstructor.
Qed.

Example conv_boolelim_true :
  [ ε |-[ de ] tBoolElim tNat tZero (tSucc tZero) tTrue ≅ tZero : tNat ].
Proof.
  refine (TermBoolElimTrue (P := tNat) _ _ _) ; repeat econstructor.
Qed.

Example conv_sumelim_inr :
  [ ε |-[ de ] tSumElim tNat tBool tBool tFalse (tRel 0) (tInr tNat tBool tTrue)
      ≅ tTrue : tBool ].
Proof.
  refine (TermSumElimInr (A := tNat) (B := tBool) (P := tBool) (hr := tRel 0)
    _ _ _ _ _ _ _ _ _ _).
  all: repeat econstructor.
Qed.

(** * Reduction and normal forms *)

Example red_boolelim_false :
  [ tBoolElim tNat tZero (tSucc tZero) tFalse ⤳ tSucc tZero ].
Proof. constructor. Qed.

Example red_sumelim_inl :
  [ tSumElim tNat tBool tNat (tRel 0) tZero (tInl tNat tBool (tSucc tZero))
      ⤳ tSucc tZero ].
Proof. exact (@sumElimInl tNat tBool tNat (tRel 0) tZero tNat tBool (tSucc tZero)). Qed.

Example whne_boolelim : whne (tBoolElim tNat tZero tZero (tRel 0)).
Proof. repeat constructor. Qed.

Example whne_sumelim : whne (tSumElim tNat tBool tNat tZero tZero (tRel 0)).
Proof. repeat constructor. Qed.

Example whnf_inl : whnf (tInl tNat tBool (tApp (tLambda tNat (tRel 0)) tZero)).
Proof. constructor. Qed.

Example neu_conv_boolelim :
  [ ε ,, tBool |-[ de ] tBoolElim tNat tZero tZero (tRel 0)
      ~ tBoolElim tNat tZero tZero (tRel 0) : tNat ].
Proof.
  assert [ |-[ de ] ε ,, tBool ] by repeat econstructor.
  refine (neuConvBool _ (P := tNat) _ _ _ _).
  - refine (neuConvRel _ tBool 0 _ (in_here ε tBool)) ; tea.
  - repeat econstructor.
  - repeat econstructor.
  - repeat econstructor.
Qed.

(** * Codes *)

Example ty_code_sum : [ ε |-[ de ] cSum (cUnit 0) (cBool 0) : U 0 ].
Proof. repeat econstructor. Qed.

Example conv_el_sum :
  [ ε |-[ de ] tEl (cSum (cUnit 0) (cBool 0))
      ≅ tSum (tEl (cUnit 0)) (tEl (cBool 0)) ].
Proof. refine (TypeElSum (l := 0) _ _) ; repeat econstructor. Qed.

Example conv_el_bool : [ ε |-[ de ] tEl (cBool 0) ≅ tBool ].
Proof. repeat econstructor. Qed.

Example conv_lift_sum :
  [ ε |-[ de ] cLift (cSum (cUnit 0) (cBool 0))
      ≅ cSum (cLift (cUnit 0)) (cLift (cBool 0)) : U 1 ].
Proof. refine (TermcLiftSum (l := 0) _ _) ; repeat econstructor. Qed.

Example red_el_sum :
  [ tEl (cSum (tRel 0) (cBool 0)) ⤳ tSum (tEl (tRel 0)) (tEl (cBool 0)) ].
Proof. constructor. Qed.

Example red_lift_unit : [ cLift (cUnit 0) ⤳ cUnit 1 ].
Proof. constructor. Qed.
