(** D5's decidability of typing and conversion in a context that
    assumes function extensionality, without univalence. D5's decision
    procedures take any context, so they decide its judgments after
    [funext_axioms n] of MLTTTarget.Funext unchanged; this file applies
    each in such a context, at the declarative instance, where the
    well-formedness of [funext_axioms n] discharges the procedures'
    precondition on the context. The examples show the procedure for
    typing accepting the variable of function extensionality at its
    type and rejecting it at ℕ.

    Source: Written here, for the axiom of MLTTTarget.Funext. The file is
    MLTTTarget.DecidabilityAxioms for that context, and, as that file
    is, not shared in LibLogRel, since each definition applies D5's own
    procedure in one line (decisions.md, 2026-11-04).

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance ConvCtx TypeConstructors.
From Loquat.MLTTTarget.Checker Require Import DecisionBasics
  CheckDecision ConvDecisionClosed Decidability.
From Loquat.MLTTTarget Require Import Axioms Funext ExamplesFunext.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Decisions after function extensionality *)

(** Well-formedness of a context after the axiom, whatever its local part. *)
Definition d5_funext_wf_ctx_dec n Δ : dec (inhabited ([|-[de] funext_axioms n ,,, Δ])) :=
  wf_ctx_dec (funext_axioms n ,,, Δ).

(** Well-formedness of a type after the axiom. *)
Definition d5_funext_wf_ty_dec n A : dec (inhabited ([funext_axioms n |-[de] A])) :=
  wf_ty_dec (funext_axioms n) A (inhabits (wfc_funext_axioms n)).

(** Typing after the axiom, at a well-formed type. *)
Definition d5_funext_typing_dec n t A :
  inhabited ([funext_axioms n |-[de] A]) ->
  dec (inhabited ([funext_axioms n |-[de] t : A])) :=
  typing_dec (funext_axioms n) t A (inhabits (wfc_funext_axioms n)).

(** Inference after the axiom: a type of the term, or none. *)
Definition d5_funext_well_typed_dec n t :
  infer_dec (fun A => inhabited ([funext_axioms n |-[de] t : A])) :=
  well_typed_dec (funext_axioms n) t (inhabits (wfc_funext_axioms n)).

(** Conversion of well-formed types, and of terms of one type, in any
    context after the axiom. *)
Definition d5_funext_conv_ty_dec n Δ A B :
  [funext_axioms n ,,, Δ |-[de] A] -> [funext_axioms n ,,, Δ |-[de] B] ->
  dec (inhabited ([funext_axioms n ,,, Δ |-[de] A ≅ B])) :=
  conv_ty_dec (funext_axioms n ,,, Δ) A B.

Definition d5_funext_conv_tm_dec n Δ A t u :
  [funext_axioms n ,,, Δ |-[de] t : A] -> [funext_axioms n ,,, Δ |-[de] u : A] ->
  dec (inhabited ([funext_axioms n ,,, Δ |-[de] t ≅ u : A])) :=
  conv_tm_dec (funext_axioms n ,,, Δ) A t u.

(** ** Examples *)

(** The procedure accepts function extensionality at level 0 at its
    type. *)
Example typing_dec_funext_var :
  exists h, d5_funext_typing_dec 0 (tRel 0) (Funext 0)
    (inhabits (wft_Funext 0 (wfc_funext_axioms 0))) = inl h.
Proof.
  destruct (d5_funext_typing_dec 0 (tRel 0) (Funext 0) _) as [h|h].
  - now exists h.
  - exfalso; exact (h (inhabits ty_funext_var)).
Qed.

(** The variable of function extensionality is not a natural number. *)
Lemma not_ty_funext_var_nat : ~ inhabited ([funext_axioms 0 |-[de] tRel 0 : tNat]).
Proof.
  intros [h]; destruct (termGen' _ _ _ h) as [[A' [[d [-> _ i]] c]]].
  inversion i; subst.
  exact (ty_conv_inj whnf_tProd whnf_tNat c).
Qed.

(** So the procedure rejects it at ℕ. *)
Example typing_dec_funext_var_nat :
  exists h, d5_funext_typing_dec 0 (tRel 0) tNat
    (inhabits (wfTypeNat (wfc_funext_axioms 0))) = inr h.
Proof.
  destruct (d5_funext_typing_dec 0 (tRel 0) tNat _) as [h|h].
  - exfalso; exact (not_ty_funext_var_nat h).
  - now exists h.
Qed.
