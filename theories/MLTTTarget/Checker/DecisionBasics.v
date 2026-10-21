(** Basic tools for the checker of D5: the type of decisions, a tactic
    refuting algorithmic conversions whose sides have different head
    constructors, the uniqueness of the type of a deeply normalising
    neutral, and weak-head normal forms computed from [inhabited]
    typing.

    Source: Adapted from MLTTSigmaId.Checker.DecisionBasics, which
    follows LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d: the
    uniqueness lemmas restate the use of dnf_det and algo_conv_dnorm in
    the section ConversionTerminates of theories/Checkers/Termination.v.
    The refutation tactic's cases of decodings, and the normal forms
    from [inhabited] typing, are written here.

    The file is D3's MLTTUniverses.Checker.DecisionBasics, with a case
    of the refutation tactic: the unit type is not a positive type.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.NormalisationDefinition,
    MLTTTarget.TypingProperties.Normalisation,
    MLTTTarget.TypingProperties.NormalisationType,
    MLTTTarget.TypingProperties.DeepNormDefinition,
    MLTTTarget.TypingProperties.DeepNormProperties,
    MLTTTarget.Algorithmic.DeepNormalisation.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  NormalisationDefinition Normalisation NormalisationType
  DeepNormDefinition DeepNormProperties.
From Loquat.MLTTTarget.Algorithmic Require Import DeepNormalisation.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** A decision of a judgment: a derivation, or a proof that there is
    none. *)
Definition dec (X : Type) : Type := X + (X -> False).

(** A conversion whose two sides have different head constructors has
    no derivation; after inverting it, so do the neutral conversions
    and positive types it may mention. *)
Ltac no_conv :=
  right ;
  let H := fresh "H" in
  intros H ; inversion H ; subst ;
  try solve [match goal with
    | H' : ConvNeuAlg _ _ _ _ |- _ => solve [inversion H']
    | H' : isPosType (tProd _ _) |- _ =>
        inversion H' ; subst ;
        match goal with Hne : whne (tProd _ _) |- _ => inversion Hne end
    | H' : isPosType (tSig _ _) |- _ =>
        inversion H' ; subst ;
        match goal with Hne : whne (tSig _ _) |- _ => inversion Hne end
    | H' : isPosType tUnit |- _ =>
        inversion H' ; subst ;
        match goal with Hne : whne tUnit |- _ => inversion Hne end
    | H' : whne _ |- _ => solve [inversion H']
    end].

(** ** The type of a neutral is determined by the neutral *)

Lemma dneu_conv_ty Γ A m n T :
  dneu Γ A m -> [Γ |-[al] m ~ n ▹ T] -> T = A.
Proof.
  intros Hm Hc.
  eapply algo_conv_dnorm in Hc.
  now eapply dnf_det in Hm.
Qed.

Lemma dneu_red_conv_ty Γ A m n T :
  dneu_red Γ A m -> [Γ |-[al] m ~h n ▹ T] -> T = A.
Proof.
  intros Hm Hc.
  eapply algo_conv_dnorm in Hc.
  now eapply dnf_det in Hm.
Qed.

(** ** Weak-head normal forms from [inhabited] typing *)

Lemma ty_norm_inh {Γ A} : inhabited ([Γ |-[de] A]) -> normalising A.
Proof. intros h; apply normalising_type; destruct h as [h]; exact (ty_norm h). Qed.

Lemma tm_norm_inh {Γ A t} : inhabited ([Γ |-[de] t : A]) -> normalising t.
Proof. intros h; apply normalising_type; destruct h as [h]; exact (tm_norm h). Qed.
