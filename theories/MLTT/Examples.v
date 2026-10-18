(** Examples of each judgment of the MLTT core: well-formed contexts and
    types, typing, conversion with β, η and the computation rules of the
    recursor, untyped and typed reduction, normal forms and neutral
    conversion.

    Source: Written here, following the declarative rules of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTT.DeclarativeTyping.

    System: MLTT. Layer: specification.
    Dependencies: MLTT.Syntax.All, MLTT.DeclarativeTyping,
    MLTT.DeclarativeInstances, Stdlib.

    License: MIT. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import DeclarativeTyping DeclarativeInstances.
Import DeclarativeTypingData.

(** * Contexts and types *)

Example wf_nat_ctx : [ |-[ de ] ε ,, tNat ].
Proof. repeat econstructor. Qed.

(** The universe is a type, and [ℕ → ℕ] is a type, built as a code in
    the universe. *)
Example wf_univ : [ ε |-[ de ] U ].
Proof. repeat econstructor. Qed.

Example wf_arr_nat : [ ε |-[ de ] arr tNat tNat ].
Proof.
  apply wfTypeUniv, wfTermProd; repeat econstructor.
Qed.

(** * Typing *)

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

(** * Conversion *)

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

(** * Reduction *)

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

(** * Normal forms and neutrals *)

Example whne_app : whne (tApp (tRel 0) tZero).
Proof. repeat constructor. Qed.

Example whnf_succ : whnf (tSucc (tApp (tLambda tNat (tRel 0)) tZero)).
Proof. constructor. Qed.

Example neu_conv_var : [ ε ,, tNat |-[ de ] tRel 0 ~ tRel 0 : tNat ].
Proof.
  refine (neuConvRel _ tNat 0 _ (in_here ε tNat)).
  now repeat econstructor.
Qed.
