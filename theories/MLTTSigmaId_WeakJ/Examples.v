(** Examples of each judgment of D2-W: well-formed contexts and types,
    typing, conversion with β, η and the computation rules of the
    eliminators, untyped and typed reduction, normal forms and neutral
    conversion, for the D1 fragment and for Σ and identity types with weak J.

    Source: Written here, following the declarative rules of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTTSigmaId_WeakJ.DeclarativeTyping.

    System: MLTTSigmaId_WeakJ. Layer: specification.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, Stdlib.

    License: MIT. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import DeclarativeTyping DeclarativeInstances.
Import DeclarativeTypingData.

(** * The D1 fragment *)

(** ** Contexts and types *)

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

(** J does not compute: on reflexivity it is neutral, and it does not
    reduce. *)
Example whne_idelim_refl :
  whne (tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero)).
Proof. constructor. Qed.

Example nored_idelim_refl u :
  [ tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero) ⤳ u ] -> False.
Proof. apply whne_nored; constructor. Qed.

(** Its computation rule holds propositionally: [tIdElimComp] proves
    that J on reflexivity equals the case of reflexivity, here with the
    constant motive [ℕ]. *)
Example ty_idelim_comp :
  [ ε |-[ de ] tIdElimComp tNat tZero tNat tZero
      : tId tNat (tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero))
          tZero ].
Proof.
  refine (wfTermIdElimComp (P := tNat) _ _ _ _).
  all: repeat econstructor.
Qed.

Example conv_idelim_comp :
  [ ε |-[ de ] tIdElimComp tNat tZero tNat tZero
      ≅ tIdElimComp tNat tZero tNat tZero
      : tId tNat (tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero))
          tZero ].
Proof.
  refine (TermIdElimComp (P := tNat) _ _ _ _ _ _).
  all: repeat econstructor.
Qed.

Example whnf_refl : whnf (tRefl tNat tZero).
Proof. constructor. Qed.

(** Neutral conversion of J, on a variable of identity type. Its last
    argument is compared by conversion, since J is neutral whatever its
    last argument. *)
Example neu_conv_idelim :
  [ ε ,, tId tNat tZero tZero |-[ de ]
      tIdElim tNat tZero tNat tZero tZero (tRel 0)
      ~ tIdElim tNat tZero tNat tZero tZero (tRel 0) : tNat ].
Proof.
  refine (neuConvId _ (A := tNat) (x := tZero) (P := tNat) (y := tZero)
    _ _ _ _ _ _).
  1-5: repeat econstructor.
  apply TermRefl.
  refine (wfVar (decl := tId tNat tZero tZero) _
    (in_here ε (tId tNat tZero tZero))).
  repeat econstructor.
Qed.

Example neu_conv_idelim_comp :
  [ ε |-[ de ] tIdElimComp tNat tZero tNat tZero
      ~ tIdElimComp tNat tZero tNat tZero
      : tId tNat (tIdElim tNat tZero tNat tZero tZero (tRefl tNat tZero))
          tZero ].
Proof.
  refine (neuConvIdComp _ (P := tNat) _ _ _ _).
  all: repeat econstructor.
Qed.
