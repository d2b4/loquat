(** Stability of the declarative judgments of D2-W under
    substitution: a well-typed substitution preserves well-formedness,
    typing and conversion, and convertible substitutions give
    convertible results. It follows from the fundamental lemma, as in
    LogRel-Coq, rather than from an induction on derivations, by
    LibLogRel's FundamentalSubstTyping at the declarative judgments. The
    instance TypingSubstLogRel has the fields ty_subst, tm_subst,
    ty_conv_subst and tm_conv_subst.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Subst and the instance TypingSubstLogRel, exported
    here instead of local.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeBoundaries
  WeakDeclarativeInstance PropertiesDefinition.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Fundamental Require Import Fundamental.
From Loquat.LibLogRel Require Import FundamentalSubstTyping.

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
    unshelve (repeat split ; [shelve|..]); intros * Ht * HΔ Hσ.
    (* LibLogRel's FundamentalSubstTyping, its judgments given and its
       hypotheses closed by the fundamental lemma and the boundaries. *)
    4: eapply (typing_subst_tm_conv (ta := de));
      [..|exact Ht|exact HΔ|exact Hσ|].
    3: eapply (typing_subst_ty_conv (ta := de));
      [..|exact Ht|exact HΔ|exact Hσ|].
    2: eapply (typing_subst_tm (ta := de));
      [..|exact Ht|exact HΔ|exact Hσ|].
    1: eapply (typing_subst_ty (ta := de));
      [..|exact Ht|exact HΔ|exact Hσ|].
    all: first [boundary | exact wf_cons_inv | intros; now apply Fundamental].
  Qed.

End Subst.

(** The four parts, as an instance of the class [TypingSubst]: its fields
    [ty_subst], [tm_subst], [ty_conv_subst] and [tm_conv_subst] are then
    the lemmas for the declarative judgments. *)

#[export, refine] Instance TypingSubstLogRel : TypingSubst de := {}.
Proof.
  all: intros ; now eapply _typing_subst.
Qed.
