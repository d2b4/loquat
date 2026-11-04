(** D5's decidability of typing and conversion in the context of the
    axioms. D5's decision procedures take any context, so they decide
    its judgments after the axioms of MLTTTarget.Axioms unchanged; this
    file applies each in such a context, at the declarative instance,
    where the well-formedness of the axioms discharges the procedures'
    precondition on the context. The examples show the procedure for
    typing accepting the variable of univalence at its type and
    rejecting it at ℕ.

    Source: Written here, for the axioms of MLTTTarget.Axioms. The file
    is D4's MLTTUnivalence.Decidability, over D5's terms and checker;
    it is not shared in LibLogRel, since each definition applies D5's
    own procedure in one line and a shared copy would take every
    procedure as an argument (decisions.md, 2026-11-04).

    System: MLTTTarget. Layer: algorithms.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericTyping,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.Checker.DecisionBasics,
    MLTTTarget.Checker.CheckDecision,
    MLTTTarget.Checker.ConvDecisionClosed,
    MLTTTarget.Checker.Decidability,
    MLTTTarget.Axioms, MLTTTarget.AxiomsTyping,
    MLTTTarget.ExamplesAxioms.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance ConvCtx TypeConstructors.
From Loquat.MLTTTarget.Checker Require Import DecisionBasics
  CheckDecision ConvDecisionClosed Decidability.
From Loquat.MLTTTarget Require Import Axioms AxiomsTyping ExamplesAxioms.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Decisions after the axioms *)

(** Well-formedness of a context after the axioms, whatever its local part. *)
Definition d5_wf_ctx_dec n Δ : dec (inhabited ([|-[de] axioms n ,,, Δ])) :=
  wf_ctx_dec (axioms n ,,, Δ).

(** Well-formedness of a type after the axioms. *)
Definition d5_wf_ty_dec n A : dec (inhabited ([axioms n |-[de] A])) :=
  wf_ty_dec (axioms n) A (inhabits (wfc_axioms n)).

(** Typing after the axioms, at a well-formed type. *)
Definition d5_typing_dec n t A :
  inhabited ([axioms n |-[de] A]) -> dec (inhabited ([axioms n |-[de] t : A])) :=
  typing_dec (axioms n) t A (inhabits (wfc_axioms n)).

(** Inference after the axioms: a type of the term, or none. *)
Definition d5_well_typed_dec n t :
  infer_dec (fun A => inhabited ([axioms n |-[de] t : A])) :=
  well_typed_dec (axioms n) t (inhabits (wfc_axioms n)).

(** Conversion of well-formed types, and of terms of one type, in any
    context after the axioms. *)
Definition d5_conv_ty_dec n Δ A B :
  [axioms n ,,, Δ |-[de] A] -> [axioms n ,,, Δ |-[de] B] ->
  dec (inhabited ([axioms n ,,, Δ |-[de] A ≅ B])) :=
  conv_ty_dec (axioms n ,,, Δ) A B.

Definition d5_conv_tm_dec n Δ A t u :
  [axioms n ,,, Δ |-[de] t : A] -> [axioms n ,,, Δ |-[de] u : A] ->
  dec (inhabited ([axioms n ,,, Δ |-[de] t ≅ u : A])) :=
  conv_tm_dec (axioms n ,,, Δ) A t u.

(** ** Examples *)

(** The procedure accepts univalence at level 0 at its type. *)
Example typing_dec_ua_var :
  exists h, d5_typing_dec 0 (tRel 1) (UA 0)
    (inhabits (wft_UA 0 (wfc_axioms 0))) = inl h.
Proof.
  destruct (d5_typing_dec 0 (tRel 1) (UA 0) _) as [h|h].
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
  exists h, d5_typing_dec 0 (tRel 1) tNat
    (inhabits (wfTypeNat (wfc_axioms 0))) = inr h.
Proof.
  destruct (d5_typing_dec 0 (tRel 1) tNat _) as [h|h].
  - exfalso; exact (not_ty_ua_var_nat h).
  - now exists h.
Qed.
