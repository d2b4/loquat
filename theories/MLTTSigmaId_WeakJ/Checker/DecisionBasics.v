(** Basic tools for the checker of D2-W: the type of
    decisions, a tactic refuting algorithmic conversions whose sides
    have different head constructors, and the uniqueness of the type of
    a deeply normalising neutral.

    Source: Written here, following LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), at commit 9ca549d: the uniqueness lemmas restate the use
    of dnf_det and algo_conv_dnorm in the section ConversionTerminates
    of theories/Checkers/Termination.v.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.AlgorithmicJudgments,
    MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.DeepNormDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeepNormProperties,
    MLTTSigmaId_WeakJ.Algorithmic.DeepNormalisation.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeepNormDefinition
  DeepNormProperties.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import DeepNormalisation.

Import AlgorithmicTypedConvData.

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
