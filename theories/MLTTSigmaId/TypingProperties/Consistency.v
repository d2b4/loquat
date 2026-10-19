(** Consistency of D2: no neutral term is typed in the empty
    context, so no closed term inhabits the empty type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationConsequences.v at commit
    9ca549d, its section Consistency. The corollary after the section, which fills in the
    instances from the logical relation, is written here.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, MLTTSigmaId.DeclarativeTyping,
    MLTTSigmaId.DeclarativeInstances, MLTTSigmaId.DeclarativeInduction,
    MLTTSigmaId.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId.TypingProperties.PropertiesDefinition,
    MLTTSigmaId.TypingProperties.NormalisationDefinition,
    MLTTSigmaId.TypingProperties.ConvCtx,
    MLTTSigmaId.TypingProperties.SubjectReduction,
    MLTTSigmaId.TypingProperties.WhClassification,
    MLTTSigmaId.TypingProperties.Substitution,
    MLTTSigmaId.TypingProperties.TypeConstructors,
    MLTTSigmaId.TypingProperties.Normalisation.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId.TypingProperties Require Import WeakDeclarativeInstance
  PropertiesDefinition NormalisationDefinition ConvCtx SubjectReduction
  WhClassification.
From Loquat.MLTTSigmaId.TypingProperties Require Substitution TypeConstructors
  Normalisation.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** ** Consistency *)
(** There are no closed proofs of false, i.e. no closed inhabitants of the empty type.*)

Section Consistency.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de} `{!Normalisation de}.

  Lemma no_neutral_empty_ctx {A t} : whne t -> [ε |-[de] t : A] -> False.
  Proof.
    intros wh; induction wh in A |- *.
    - intros [? [[? [?? h]]]]%termGen'; inversion h.
    - intros [? [[? [? []]]]]%termGen'; eauto.
    - intros [? [[? []]]]%termGen'; eauto.
    - intros [? [[? []]]]%termGen'; eauto.
    - intros [? [[? [? []]]]]%termGen'; eauto.
    - intros [? [[? [? []]]]]%termGen'; eauto.
    - intros [? [[?]]]%termGen'; eauto.
  Qed.

  Lemma wty_norm {Γ t A} : [Γ |- t : A] ->
    ∑ wh, [× whnf wh, [Γ |- t ⤳* wh : A]& [Γ |- wh : A]].
  Proof.
    intros wtyt.
    pose proof (tm_norm wtyt) as [wh red].
    pose proof (h := subject_reduction _ _ _ _ wtyt red).
    assert [Γ |- wh : A] by (eapply subject_reduction_raw; tea).
    now eexists.
  Qed.

  Lemma consistency {t} : [ε |- t : tEmpty] -> False.
  Proof.
    intros [wh []]%wty_norm; refold.
    eapply no_neutral_empty_ctx; tea.
    eapply empty_isEmpty; tea.
  Qed.

End Consistency.

(** ** Consistency, closed *)

(** The instances of [TypingSubst], [TypeConstructorsInj] and
    [Normalisation] come from the logical relation. *)

Import Substitution TypeConstructors Normalisation.

Theorem no_neutral_empty_ctx_closed A t :
  whne t -> [ε |-[de] t : A] -> False.
Proof. now apply no_neutral_empty_ctx. Qed.

Theorem consistency_closed t : [ε |-[de] t : tEmpty] -> False.
Proof. now apply consistency. Qed.
