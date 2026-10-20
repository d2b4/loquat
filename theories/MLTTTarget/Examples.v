(** Examples of each judgment of D5: well-formed contexts and types,
    typing, conversion with β, η and the computation rules of the
    eliminators, untyped and typed reduction, normal forms and neutral
    conversion, for the D1 fragment and for Σ and identity types. The
    examples of codes, decoding and lifts are in
    MLTTTarget.ExamplesUniverses, and those of unit, booleans and sums
    in MLTTTarget.ExamplesUnitBoolSum.

    Source: Written here, following the declarative rules of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTTTarget.DeclarativeTyping.

    System: MLTTTarget. Layer: specification.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances, Stdlib.

    License: MIT. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
Import DeclarativeTypingData.

(** * The D1 fragment *)

(** ** Contexts and types *)

Example wf_nat_ctx : [ |-[ de ] ε ,, tNat ].
Proof. repeat econstructor. Qed.

(** The lowest universe is a type, and so is [ℕ → ℕ]. *)
Example wf_univ : [ ε |-[ de ] U 0 ].
Proof. repeat econstructor. Qed.

Example wf_arr_nat : [ ε |-[ de ] arr tNat tNat ].
Proof.
  apply wfTypeProd; repeat econstructor.
Qed.

(** ** Typing *)

(** The identity function on natural numbers. *)
Example ty_id_nat : [ ε |-[ de ] tLambda tNat (tRel 0) : arr tNat tNat ].
Proof.
  apply wfTermLam; [now repeat econstructor|].
  refine (wfVar (decl := tNat) _ (in_here ε tNat)).
  now repeat econstructor.
Qed.

(** Ex falso: under a hypothesis of the empty type, any type of the
    context is inhabited; here [ℕ]. *)
Example ty_empty_elim :
  [ ε ,, tEmpty |-[ de ] tEmptyElim tNat (tRel 0) : tNat ].
Proof.
  refine (wfTermEmptyElim (P := tNat) (e := tRel 0) _ _).
  - repeat econstructor.
  - refine (wfVar (decl := tEmpty) _ (in_here ε tEmpty)).
    now repeat econstructor.
Qed.

(** ** Conversion *)

Example conv_beta :
  [ ε |-[ de ] tApp (tLambda tNat (tRel 0)) tZero ≅ tZero : tNat ].
Proof.
  refine (TermBRed (A := tNat) (B := tNat) (t := tRel 0) (a := tZero) _ _ _).
  - repeat econstructor.
  - refine (wfVar (decl := tNat) _ (in_here ε tNat)).
  now repeat econstructor.
  - repeat econstructor.
Qed.

(** η: the identity function equals its own η-expansion. *)
Example conv_eta :
  [ ε |-[ de ] tLambda tNat (eta_expand (tLambda tNat (tRel 0)))
      ≅ tLambda tNat (tRel 0) : arr tNat tNat ].
Proof. apply TermFunEta, ty_id_nat. Qed.

(** The recursor on zero returns its base case. *)
Example conv_natelim_zero :
  [ ε |-[ de ] tNatElim tNat tZero (tLambda tNat (tLambda tNat (tRel 0))) tZero
      ≅ tZero : tNat ].
Proof.
  refine (TermNatElimZero (P := tNat) (hz := tZero)
    (hs := tLambda tNat (tLambda tNat (tRel 0))) _ _ _).
  - repeat econstructor.
  - repeat econstructor.
  - cbn. apply wfTermLam; [now repeat econstructor|].
    apply wfTermLam; [now repeat econstructor|].
    refine (wfVar (decl := tNat) _ (in_here (ε ,, tNat) tNat)).
    repeat econstructor.
Qed.

Example conv_type_refl : [ ε |-[ de ] tNat ≅ tNat ].
Proof. repeat econstructor. Qed.

(** ** Reduction *)

Example red_beta : [ tApp (tLambda tNat (tRel 0)) tZero ⤳ tZero ].
Proof. exact (@BRed tNat tZero (tRel 0)). Qed.

Example red_natelim_succ :
  [ tNatElim tNat tZero (tRel 0) (tSucc tZero) ⤳*
    tApp (tApp (tRel 0) tZero) (tNatElim tNat tZero (tRel 0) tZero) ].
Proof. eapply redSuccAlg; [apply natElimSucc | apply redIdAlg]. Qed.

Example red_typed :
  [ ε |-[ de ] tApp (tLambda tNat (tRel 0)) tZero ⤳* tZero : tNat ].
Proof.
  split.
  - refine (wfTermApp (A := tNat) (B := tNat) _ _); [apply ty_id_nat | repeat econstructor].
  - eapply redSuccAlg; [apply red_beta | apply redIdAlg].
  - apply conv_beta.
Qed.

(** ** Normal forms and neutrals *)

Example whne_app : whne (tApp (tRel 0) tZero).
Proof. repeat constructor. Qed.

Example whnf_succ : whnf (tSucc (tApp (tLambda tNat (tRel 0)) tZero)).
Proof. constructor. Qed.

Example neu_conv_var : [ ε ,, tNat |-[ de ] tRel 0 ~ tRel 0 : tNat ].
Proof.
  refine (neuConvRel _ tNat 0 _ (in_here ε tNat)).
  now repeat econstructor.
Qed.

(** * Σ types *)

Example wf_sig : [ ε |-[ de ] tSig tNat tNat ].
Proof. apply wfTypeSig; repeat econstructor. Qed.

Example ty_pair : [ ε |-[ de ] tPair tNat tNat tZero tZero : tSig tNat tNat ].
Proof. apply wfTermPair; repeat econstructor. Qed.

(** The first projection of a pair computes, judgmentally and by
    reduction. *)
Example conv_fst_beta :
  [ ε |-[ de ] tFst (tPair tNat tNat tZero tZero) ≅ tZero : tNat ].
Proof. apply TermFstBeta; repeat econstructor. Qed.

Example red_snd_pair : [ tSnd (tPair tNat tNat tZero (tSucc tZero)) ⤳ tSucc tZero ].
Proof. exact (@sndPair tNat tNat tZero (tSucc tZero)). Qed.

(** η for pairs: a variable of Σ type equals the pair of its
    projections. *)
Example conv_pair_eta :
  [ ε ,, tSig tNat tNat |-[ de ]
      tPair tNat tNat (tFst (tRel 0)) (tSnd (tRel 0)) ≅ tRel 0 : tSig tNat tNat ].
Proof.
  apply TermPairEta.
  refine (wfVar (decl := tSig tNat tNat) _ (in_here ε (tSig tNat tNat))).
  constructor; [constructor | apply wf_sig].
Qed.

Example whne_snd : whne (tSnd (tRel 0)).
Proof. repeat constructor. Qed.

(** * Identity types *)

Example ty_refl : [ ε |-[ de ] tRefl tNat tZero : tId tNat tZero tZero ].
Proof. apply wfTermRefl; repeat econstructor. Qed.

Example red_idelim_refl :
  [ tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero) ⤳ tZero ].
Proof. exact (@idElimRefl tNat tZero tNat tZero tZero tNat tZero). Qed.

(** J computes on reflexivity, judgmentally: here with the constant
    motive [ℕ]. *)
Example conv_idelim_refl :
  [ ε |-[ de ] tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero)
      ≅ tZero : tNat ].
Proof.
  refine (TermIdElimRefl (P := tNat) _ _ _ _ _ _ _ _ _ _).
  all: repeat econstructor.
Qed.

Example whnf_refl : whnf (tRefl tNat tZero).
Proof. constructor. Qed.

(** Neutral conversion of an eliminator of identity types, on a
    variable of identity type. *)
Example neu_conv_idelim :
  [ ε ,, tId tNat tZero tZero |-[ de ]
      tIdElim tNat tZero tNat tZero tZero (tRel 0)
      ~ tIdElim tNat tZero tNat tZero tZero (tRel 0) : tNat ].
Proof.
  refine (neuConvId _ (A := tNat) (x := tZero) (P := tNat) (y := tZero)
    _ _ _ _ _ _).
  1-5: repeat econstructor.
  refine (neuConvRel _ (tId tNat tZero tZero) 0 _
    (in_here ε (tId tNat tZero tZero))).
  repeat econstructor.
Qed.
