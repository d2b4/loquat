(** Decidability over a signature of D5: whether a signature is well
    formed, and, over a well-formed one, each of the four judgments, are
    decided by D5's deciders on the elaboration, the signature's own by
    induction on its declarations. Each decides the judgment up to
    [inhabited], on the domain of D5's: a well-formed signature, a
    well-formed type for typing, and the derivations of a conversion's
    sides.

    Source: Written here, for the signatures of
    MLTTTarget.Signature.Judgments.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.Checker Require Import DecisionBasics Decidability
  ConvDecisionClosed.
From Loquat.MLTTTarget.Signature Require Import Judgments Properties.
Import DeclarativeTypingData.

(** ** The judgments over a well-formed signature *)

Definition wf_sig_ctx_inh {Σ} (w : inhabited (WfSig Σ)) : inhabited ([|-[de] sig_ctx Σ]) :=
  match w with inhabits w => inhabits (wf_sig_ctx w) end.

Definition sig_wf_ty_dec Σ A : inhabited (WfSig Σ) -> dec (inhabited (SigWfType Σ A)).
Proof.
  intros w; exact (wf_ty_dec _ _ (wf_sig_ctx_inh w)).
Defined. (* computes: a decider, run by reduction *)

Definition sig_typing_dec Σ t A : inhabited (WfSig Σ) -> inhabited (SigWfType Σ A) ->
  dec (inhabited (SigTyping Σ t A)).
Proof.
  intros w hA; exact (typing_dec _ _ _ (wf_sig_ctx_inh w) hA).
Defined. (* computes: a decider, run by reduction *)

(** A conversion's inputs carry the derivations of its sides. *)
Definition sig_conv_ty_dec Σ A B : SigWfType Σ A -> SigWfType Σ B ->
  dec (inhabited (SigConvType Σ A B)).
Proof.
  exact (conv_ty_dec _ _ _).
Defined. (* computes: a decider, run by reduction *)

Definition sig_conv_tm_dec Σ A t u : SigTyping Σ t A -> SigTyping Σ u A ->
  dec (inhabited (SigConvTerm Σ t u A)).
Proof.
  exact (conv_tm_dec _ _ _ _).
Defined. (* computes: a decider, run by reduction *)

(** ** Well-formed signatures *)

(** Each declaration's type, then its body, is checked in the
    signature before it. *)
Definition sig_wf_dec Σ : dec (inhabited (WfSig Σ)).
Proof.
  induction Σ as [|e Σ IH].
  - left; do 2 constructor.
  - destruct IH as [wΣ|nΣ].
    2: right; intros [h]; apply nΣ; inversion h; now constructor.
    destruct (sig_wf_ty_dec Σ (entry_type e) wΣ) as [hA|nA].
    2: right; intros [h]; apply nA; inversion h; subst; now constructor.
    destruct e as [A|A t|A t]; cbn in hA.
    + left; destruct wΣ as [w], hA as [hA]; now do 2 constructor.
    + destruct (sig_typing_dec Σ t A wΣ hA) as [ht|nt].
      2: right; intros [h]; apply nt; inversion h; subst; now constructor.
      left; destruct wΣ as [w], hA as [hA], ht as [ht]; now do 2 constructor.
    + destruct (sig_typing_dec Σ t A wΣ hA) as [ht|nt].
      2: right; intros [h]; apply nt; inversion h; subst; now constructor.
      left; destruct wΣ as [w], hA as [hA], ht as [ht]; now do 2 constructor.
Defined. (* computes: a decider, run by reduction *)
