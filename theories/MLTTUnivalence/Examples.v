(** Examples of D4 at the declarative instance: the context of axioms
    is well formed, the axioms are variables of their types, a context
    of D4 extends it, and univalence gives, for the code of ℕ, a centre
    of contraction: a code with an equivalence from the decoding of ℕ.
    Under weakening, the centre stays typed and the axioms stay
    variables.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    2013), sections 3.5 and 4.4, for the axioms of
    MLTTUnivalence.Axioms.

    System: MLTTUnivalence. Layer: specification.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericTyping,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.TypingProperties.DeclarativeProperties,
    MLTTUniverses.TypingProperties.WeakDeclarativeInstance,
    MLTTUnivalence.Axioms, MLTTUnivalence.AxiomsTyping,
    MLTTUnivalence.Weakening, Stdlib.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import DeclarativeProperties
  WeakDeclarativeInstance.
From Loquat.MLTTUnivalence Require Import Axioms AxiomsTyping Weakening.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** The context assuming univalence and resizing at levels 0 and 1. *)
Example wf_axioms_1 : [ |-[ de ] axioms 1 ].
Proof. apply wfc_axioms. Qed.

(** Univalence and resizing at level 0 are the two variables of
    [axioms 0]. *)
Example ty_ua_var : [ axioms 0 |-[ de ] tRel 1 : UA 0 ].
Proof.
  rewrite <- (UA_ren 0 ↑), <- (UA_ren 0 ↑) at 1.
  refine (wfVar _ (in_there _ _ _ _ (in_here _ _))).
  exact (wfc_axioms 0).
Qed.

Example ty_resize_var : [ axioms 0 |-[ de ] tRel 0 : Resize 0 ].
Proof.
  rewrite <- (Resize_ren 0 ↑) at 1.
  refine (wfVar _ (in_here _ _)).
  exact (wfc_axioms 0).
Qed.

(** A context of D4: one local variable of type ℕ after the axioms. *)
Example ctx_nat : D4Context (axioms 0 ,, tNat) :=
  D4Context_cons tNat (axioms_D4Context 0).

Example wf_ctx_nat : [ |-[ de ] axioms 0 ,, tNat ].
Proof. apply concons; [exact (wfc_axioms 0) | apply wfTypeNat; exact (wfc_axioms 0)]. Qed.

(** Univalence at the code of ℕ: its centre of
    contraction is a code with an equivalence from the decoding of ℕ. *)
Example ty_ua_center :
  [ axioms 0 |-[ de ] tFst (tApp (tRel 1) (cNat 0))
      : tSig (U 0) (Equiv (tEl (cNat 0)) (tEl (tRel 0))) ].
Proof.
  assert (H : [ axioms 0 |-[ de ] tApp (tRel 1) (cNat 0)
    : (isContr (tSig (U 0) (Equiv (tEl (tRel 1)) (tEl (tRel 0)))))[(cNat 0)..] ])
    by (eapply wfTermApp; [exact ty_ua_var | apply wfTermcNat; exact (wfc_axioms 0)]).
  rewrite isContr_subst in H; cbn in H; rewrite Equiv_subst in H; cbn in H.
  unfold isContr in H.
  eapply wfTermFst; exact H.
Qed.

(** ** Weakening *)

(** After a local variable of type ℕ, univalence at level 0 of
    [axioms 1] is the variable 4. *)
Example ty_ua_axiom_nat : [ axioms 1 ,, tNat |-[ de ] tRel 4 : UA 0 ].
Proof.
  refine (ty_ua_axiom (D4Context_cons tNat (axioms_D4Context 1)) 0 _ _).
  - cbn; auto.
  - apply concons; [exact (wfc_axioms 1) | apply wfTypeNat; exact (wfc_axioms 1)].
Qed.

(** The centre of contraction at the code of ℕ, weakened by a local
    variable of type ℕ. *)
Example ty_ua_center_wk :
  [ axioms 0 ,, tNat |-[ de ] (tFst (tApp (tRel 1) (cNat 0)))⟨@wk1 (axioms 0) tNat⟩
      : (tSig (U 0) (Equiv (tEl (cNat 0)) (tEl (tRel 0))))⟨@wk1 (axioms 0) tNat⟩ ].
Proof. apply typing_wk; [exact ty_ua_center | exact wf_ctx_nat]. Qed.
