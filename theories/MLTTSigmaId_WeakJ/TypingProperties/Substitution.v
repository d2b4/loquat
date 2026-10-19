(** Stability of the declarative judgments of D2-W under
    substitution: a well-typed substitution preserves well-formedness,
    typing and conversion, and convertible substitutions give
    convertible results. It follows from the fundamental lemma.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Subst and the instance TypingSubstLogRel, stated here
    as four lemmas instead of an instance of the class TypingSubst.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: MLTT.Utils, MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    MLTTSigmaId_WeakJ.NotationsLogRel, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId_WeakJ.LogicalRelation, MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity, MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.Induction, MLTTSigmaId_WeakJ.Fundamental.Definitions,
    MLTTSigmaId_WeakJ.Fundamental.Fundamental.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTT Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll NotationsLogRel DeclarativeTyping
  DeclarativeInstances DeclarativeInduction LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeBoundaries
  WeakDeclarativeInstance.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Irrelevance Induction.
From Loquat.MLTTSigmaId_WeakJ.Fundamental Require Import Definitions Fundamental.

Set Printing Primitive Projection Parameters.

(** ** Stability of typing under substitution *)

(** A priori, we could obtain this by a painful inductive argument, but things are quite a bit easier this way. *)

Import DeclarativeTypingData.

Section Subst.

Import WeakDeclarativeTypingProperties WeakDeclarativeTypingData.

  Lemma _typing_subst : WfDeclInductionConcl
    (fun _ => True)
    (fun Γ A => forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- A[σ]])
    (fun Γ A t => forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] : A[σ]])
    (fun Γ A B => forall Δ σ σ', [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] -> [Δ |- A[σ] ≅ B[σ']])
    (fun Γ A t u => forall Δ σ σ', [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] -> [Δ |- t[σ] ≅ u[σ'] : A[σ]]).
  Proof.
    unshelve (repeat split ; [shelve|..]).
    - intros Γ ? Ht * HΔ Hσ.
      unshelve eapply Fundamental_subst in Hσ as [].
      1,3: boundary.
      apply Fundamental in Ht as [VΓ VA].
      unshelve eapply escape, VA ; tea.
      unshelve eapply irrelevanceSubst ; eassumption.
    - intros * Ht * HΔ Hσ.
      unshelve eapply Fundamental_subst in Hσ as [].
      1,3: boundary.
      apply Fundamental in Ht as [VΓ [VA] [Vt]].
      unshelve eapply escapeTerm, Vt ; tea.
      unshelve eapply irrelevanceSubst ; eassumption.
    - intros * Ht * HΔ Hσ.
      unshelve eapply Fundamental_subst_conv in Hσ as [].
      1,3: boundary.
      apply Fundamental in Ht as [VΓ VA] ; cbn in *.
      unshelve eapply LogicalRelation.Escape.escapeEq.
      2: unshelve eapply VA ; tea; now eapply irrelevanceSubst.
    - intros * Ht * HΔ Hσ.
      unshelve eapply Fundamental_subst_conv in Hσ as [? Vσ].
      1,3: boundary.
      apply Fundamental in Ht as [VΓ VA Vtu] ; cbn in *.
      eapply (irrelevanceSubst _ VΓ _ HΔ) in Vσ; instValid Vσ; now escape.
  Qed.

End Subst.

(** The four parts, stated for the declarative judgments. *)

Lemma ty_subst {Γ Δ σ A} :
  [|- Δ] -> [Δ |-s σ : Γ] -> [Γ |- A] -> [Δ |- A[σ]].
Proof. intros; now eapply _typing_subst. Qed.

Lemma tm_subst {Γ Δ σ A t} :
  [|- Δ] -> [Δ |-s σ : Γ] -> [Γ |- t : A] -> [Δ |- t[σ] : A[σ]].
Proof. intros; now eapply _typing_subst. Qed.

Lemma ty_conv_subst {Γ Δ σ σ' A B} :
  [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] -> [Γ |- A ≅ B] -> [Δ |- A[σ] ≅ B[σ']].
Proof. intros; now eapply _typing_subst. Qed.

Lemma tm_conv_subst {Γ Δ σ σ' A t u} :
  [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] -> [Γ |- t ≅ u : A] -> [Δ |- t[σ] ≅ u[σ'] : A[σ]].
Proof. intros; now eapply _typing_subst. Qed.
