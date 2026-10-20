(** D4's stability under substitution, subject reduction and weak-head
    normalization. D4's judgments are D3's in contexts that begin with
    the axioms, so D3's theorems apply to them unchanged; this file
    applies each in a context of D4, at the declarative instance.
    Univalence at a code variable, instantiated at the code of ℕ, is
    univalence at the code of ℕ; a β-redex around it reduces to its
    centre of contraction, typed at each step; and that centre is
    weak-head normal, but neutral, stuck on the axiom, which is why D3's
    canonicity does not carry over to D4.

    Source: Written here, for the axioms of MLTTUnivalence.Axioms.

    System: MLTTUnivalence. Layer: syntactic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericTyping,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.TypingProperties.WeakDeclarativeInstance,
    MLTTUniverses.TypingProperties.NormalisationDefinition,
    MLTTUniverses.TypingProperties.Substitution,
    MLTTUniverses.TypingProperties.SubjectReduction,
    MLTTUniverses.TypingProperties.Normalisation,
    MLTTUnivalence.Axioms, MLTTUnivalence.AxiomsTyping,
    MLTTUnivalence.Weakening, MLTTUnivalence.Examples.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import
  WeakDeclarativeInstance NormalisationDefinition Substitution
  SubjectReduction Normalisation.
From Loquat.MLTTUnivalence Require Import Axioms AxiomsTyping Weakening
  Examples.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Substitution *)

(** A context of D4: one local code of [U 0] after the axioms. *)
Example ctx_code : D4Context (axioms 0 ,, U 0) :=
  D4Context_cons (U 0) (axioms_D4Context 0).

Example wf_ctx_code : [ |-[ de ] axioms 0 ,, U 0 ].
Proof.
  apply concons; [exact (wfc_axioms 0) | apply wfTypeU; exact (wfc_axioms 0)].
Qed.

Example ty_cNat_axioms : [ axioms 0 |-[ de ] cNat 0 : U 0 ].
Proof. apply wfTermcNat; exact (wfc_axioms 0). Qed.

(** Univalence at the local code: its centre of contraction is a code
    with an equivalence from the local code's decoding. *)
Example ty_ua_center_var :
  [ axioms 0 ,, U 0 |-[ de ] tFst (tApp (tRel 2) (tRel 0))
      : tSig (U 0) (Equiv (tEl (tRel 1)) (tEl (tRel 0))) ].
Proof.
  assert (Hua : [ axioms 0 ,, U 0 |-[ de ] tRel 2 : UA 0 ])
    by (refine (ty_ua_axiom ctx_code 0 _ wf_ctx_code); cbn; auto).
  assert (H : [ axioms 0 ,, U 0 |-[ de ] tApp (tRel 2) (tRel 0)
    : (isContr (tSig (U 0) (Equiv (tEl (tRel 1)) (tEl (tRel 0)))))[(tRel 0)..] ])
    by (eapply wfTermApp; [exact Hua | exact (wfVar wf_ctx_code (in_here _ _))]).
  rewrite isContr_subst in H; cbn in H; rewrite Equiv_subst in H; cbn in H.
  unfold isContr in H.
  eapply wfTermFst; exact H.
Qed.

(** Stability under substitution: instantiating the local code at the
    code of ℕ gives univalence at the code of ℕ, the statement of
    [ty_ua_center]. *)
Example ty_ua_center_subst :
  [ axioms 0 |-[ de ] tFst (tApp (tRel 1) (cNat 0))
      : tSig (U 0) (Equiv (tEl (cNat 0)) (tEl (tRel 0))) ].
Proof.
  pose proof (fst (snd (typing_subst1 _ _ _ ty_cNat_axioms)) _ _ ty_ua_center_var) as H.
  cbn in H; rewrite Equiv_subst in H; cbn in H.
  exact H.
Qed.

(** ** Subject reduction *)

(** A β-redex whose body is univalence at the bound code. *)
Example ty_ua_redex :
  [ axioms 0 |-[ de ] tApp (tLambda (U 0) (tFst (tApp (tRel 2) (tRel 0)))) (cNat 0)
      : tSig (U 0) (Equiv (tEl (cNat 0)) (tEl (tRel 0))) ].
Proof.
  assert (H : [ axioms 0 |-[ de ] tApp (tLambda (U 0) (tFst (tApp (tRel 2) (tRel 0)))) (cNat 0)
    : (tSig (U 0) (Equiv (tEl (tRel 1)) (tEl (tRel 0))))[(cNat 0)..] ]).
  { eapply wfTermApp; [|exact ty_cNat_axioms].
    apply wfTermLam; [apply wfTypeU; exact (wfc_axioms 0) | exact ty_ua_center_var]. }
  cbn in H; rewrite Equiv_subst in H; cbn in H.
  exact H.
Qed.

(** The redex reduces to the centre at the code of ℕ, and subject
    reduction types the reduction. *)
Example red_ua_redex :
  inhabited ([ axioms 0 |-[ de ]
    tApp (tLambda (U 0) (tFst (tApp (tRel 2) (tRel 0)))) (cNat 0)
      ⤳* tFst (tApp (tRel 1) (cNat 0))
      : tSig (U 0) (Equiv (tEl (cNat 0)) (tEl (tRel 0))) ]).
Proof. exact (subject_reduction ty_ua_redex (redalg_one_step BRed)). Qed.

(** ** Weak-head normalization *)

(** The centre at the code of ℕ normalises. *)
Example norm_ua_center : inhabited (normalising (tFst (tApp (tRel 1) (cNat 0)))).
Proof. exact (tm_norm ty_ua_center). Qed.

(** It is already a weak-head normal form, and a neutral one: it is
    stuck on the variable of univalence, not a pair. *)
Example whne_ua_center : whne (tFst (tApp (tRel 1) (cNat 0))).
Proof. repeat constructor. Qed.
