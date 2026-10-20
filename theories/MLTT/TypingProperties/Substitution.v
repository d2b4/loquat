(** Stability of the declarative judgments of the MLTT core under
    substitution: a well-typed substitution preserves well-formedness,
    typing and conversion, and convertible substitutions give
    convertible results. It follows from the fundamental lemma, as in
    LogRel-Coq, rather than from an induction on derivations. The
    instance TypingSubstLogRel has the fields ty_subst, tm_subst,
    ty_conv_subst and tm_conv_subst.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Subst and the instance TypingSubstLogRel, exported
    here instead of local.

    System: MLTT. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.DeclarativeTyping,
    MLTT.DeclarativeInstances, MLTT.DeclarativeInduction,
    MLTT.TypingProperties.DeclarativeBoundaries,
    MLTT.TypingProperties.WeakDeclarativeInstance,
    MLTT.TypingProperties.PropertiesDefinition, MLTT.LogicalRelation, MLTT.LogicalRelation.Properties,
    MLTT.Validity.Validity, MLTT.Validity.Irrelevance,
    MLTT.Validity.Induction, MLTT.Fundamental.Definitions,
    MLTT.Fundamental.Fundamental.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction LogicalRelation.
From Loquat.MLTT.TypingProperties Require Import DeclarativeBoundaries
  WeakDeclarativeInstance PropertiesDefinition.
From Loquat.MLTT.LogicalRelation Require Import Properties.
From Loquat.MLTT.Validity Require Import Validity Irrelevance Induction.
From Loquat.MLTT.Fundamental Require Import Definitions Fundamental.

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

(** The four parts, as an instance of the class [TypingSubst]: its fields
    [ty_subst], [tm_subst], [ty_conv_subst] and [tm_conv_subst] are then
    the lemmas for the declarative judgments. *)

#[export, refine] Instance TypingSubstLogRel : TypingSubst de := {}.
Proof.
  all: intros ; now eapply _typing_subst.
Qed.
