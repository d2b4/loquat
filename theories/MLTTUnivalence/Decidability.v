(** D4's decidability of typing and conversion. D4's judgments are D3's
    in contexts that begin with the axioms, and D3's decision procedures
    take any context, so they decide D4's judgments unchanged; this file
    applies each in a context of D4, at the declarative instance, where
    the well-formedness of the axioms discharges the procedures'
    precondition on the context. The examples show the procedure for
    typing accepting the variable of univalence at its type and
    rejecting it at ℕ. The file is D5's DecidabilityAxioms.v but for
    its names and its system's checker; it is not shared in LibLogRel,
    since each definition applies its system's own procedure in one
    line and a shared copy would take every procedure as an argument
    (decisions.md, 2026-11-04).

    Source: Written here, for the axioms of MLTTUnivalence.Axioms.

    System: MLTTUnivalence. Layer: algorithms.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericTyping,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.TypingProperties.WeakDeclarativeInstance,
    MLTTUniverses.TypingProperties.ConvCtx,
    MLTTUniverses.TypingProperties.TypeConstructors,
    MLTTUniverses.Checker.DecisionBasics,
    MLTTUniverses.Checker.CheckDecision,
    MLTTUniverses.Checker.ConvDecisionClosed,
    MLTTUniverses.Checker.Decidability,
    MLTTUnivalence.Axioms, MLTTUnivalence.AxiomsTyping,
    MLTTUnivalence.Examples.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import
  WeakDeclarativeInstance ConvCtx TypeConstructors.
From Loquat.MLTTUniverses.Checker Require Import DecisionBasics
  CheckDecision ConvDecisionClosed Decidability.
From Loquat.MLTTUnivalence Require Import Axioms AxiomsTyping Examples.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Decisions in a context of D4 *)

(** Well-formedness of a context of D4, whatever its local part. *)
Definition d4_wf_ctx_dec n Δ : dec (inhabited ([|-[de] axioms n ,,, Δ])) :=
  wf_ctx_dec (axioms n ,,, Δ).

(** Well-formedness of a type after the axioms. *)
Definition d4_wf_ty_dec n A : dec (inhabited ([axioms n |-[de] A])) :=
  wf_ty_dec (axioms n) A (inhabits (wfc_axioms n)).

(** Typing after the axioms, at a well-formed type. *)
Definition d4_typing_dec n t A :
  inhabited ([axioms n |-[de] A]) -> dec (inhabited ([axioms n |-[de] t : A])) :=
  typing_dec (axioms n) t A (inhabits (wfc_axioms n)).

(** Inference after the axioms: a type of the term, or none. *)
Definition d4_well_typed_dec n t :
  infer_dec (fun A => inhabited ([axioms n |-[de] t : A])) :=
  well_typed_dec (axioms n) t (inhabits (wfc_axioms n)).

(** Conversion of well-formed types, and of terms of one type, in any
    context of D4. *)
Definition d4_conv_ty_dec n Δ A B :
  [axioms n ,,, Δ |-[de] A] -> [axioms n ,,, Δ |-[de] B] ->
  dec (inhabited ([axioms n ,,, Δ |-[de] A ≅ B])) :=
  conv_ty_dec (axioms n ,,, Δ) A B.

Definition d4_conv_tm_dec n Δ A t u :
  [axioms n ,,, Δ |-[de] t : A] -> [axioms n ,,, Δ |-[de] u : A] ->
  dec (inhabited ([axioms n ,,, Δ |-[de] t ≅ u : A])) :=
  conv_tm_dec (axioms n ,,, Δ) A t u.

(** ** Examples *)

(** The procedure accepts univalence at level 0 at its type. *)
Example typing_dec_ua_var :
  exists h, d4_typing_dec 0 (tRel 1) (UA 0)
    (inhabits (wft_UA 0 (wfc_axioms 0))) = inl h.
Proof.
  destruct (d4_typing_dec 0 (tRel 1) (UA 0) _) as [h|h].
  - now exists h.
  - exfalso; exact (h (inhabits ty_ua_var)).
Qed.

(** The variable of univalence is not a natural number. *)
Lemma not_ty_ua_var_nat : ~ inhabited ([axioms 0 |-[de] tRel 1 : tNat]).
Proof.
  intros [h]; destruct (termGen' _ _ _ h) as [[A' [[d [-> _ i]] c]]].
  inversion i; subst.
  match goal with H : in_ctx _ 0 _ |- _ => inversion H; subst end.
  exact (ty_conv_inj whnf_tProd whnf_tNat c).
Qed.

(** So the procedure rejects it at ℕ. *)
Example typing_dec_ua_var_nat :
  exists h, d4_typing_dec 0 (tRel 1) tNat
    (inhabits (wfTypeNat (wfc_axioms 0))) = inr h.
Proof.
  destruct (d4_typing_dec 0 (tRel 1) tNat _) as [h|h].
  - exfalso; exact (not_ty_ua_var_nat h).
  - now exists h.
Qed.
