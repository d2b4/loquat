(** Consequences of the stability of the declarative judgments of D2-W
    under substitution: reflexivity of context conversion, substitution
    of one and of two terms, and context conversion of one type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    section MoreSubst.

    The file gives the instances of the classes of LibLogRel's
    SubstProperties at the declarative rules and the substitution
    theorem. ctx_refl and _stability1 are instances of LibLogRel's
    SubstStability, and typing_subst1 and typing_subst2 of LibLogRel's
    SubstSingle, where their proofs are, generic over the terms; the
    library's other lemmas are used directly.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import
  WeakDeclarativeInstance PropertiesDefinition.
From Loquat.LibLogRel Require Import SubstProperties.
From Loquat.LibLogRel Require SubstBasics SubstStability SubstSingle.

(** Many lemmas in this file, prefixed by an underscore, have extraneous premises, which we cannot remove immediately because of circular dependencies. The stronger version which one wants to use is the one without underscore. *)

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** The library's hypotheses (LibLogRel's SubstProperties) at the
    declarative rules and the substitution theorem. *)
#[export] Instance SubstBaseProperties_de :
  SubstBaseProperties (term := term) (ta := de).
Proof.
  constructor.
  - intros * wfΓ hin; exact (wfVar wfΓ hin).
  - intros * h; inversion h; split; assumption.
  - intros * h; exact (TypeRefl h).
  - intros * h; exact (TermRefl h).
Qed.

#[export] Instance SubstTheoremProperties_de `{!TypingSubst de} :
  SubstTheoremProperties (term := term) (ta := de).
Proof.
  constructor; intros * wfΔ hσ h.
  - exact (ty_subst wfΔ hσ h).
  - exact (tm_subst wfΔ hσ h).
  - exact (ty_conv_subst wfΔ (SubstBasics.subst_refl hσ) h).
  - exact (tm_conv_subst wfΔ (SubstBasics.subst_refl hσ) h).
Qed.

#[export] Instance SubstConvProperties_de `{!TypingSubst de} :
  SubstConvProperties (term := term) (ta := de).
Proof.
  constructor; intros * wfΔ hσ h.
  - exact (ty_conv_subst wfΔ hσ h).
  - exact (tm_conv_subst wfΔ hσ h).
Qed.

Section MoreSubst.

  Context `{!TypingSubst de}.

  Lemma ctx_refl Γ :
    [|- Γ] ->
    [|- Γ ≅ Γ].
  Proof. exact SubstStability.ctx_refl. Qed.

  Theorem typing_subst1 Γ T :
  (forall (t : term), [Γ |- t : T] ->
    forall (A : term), [Γ,, T |- A] -> [Γ |- A[t..]]) ×
  (forall (t : term), [Γ |- t : T] ->
    forall (A u : term), [Γ,, T |- u : A] -> [Γ |- u[t..] : A[t..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A B : term), [Γ,, T |- A ≅ B] -> [Γ |- A[t..] ≅ B[t'..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A u v : term), [Γ,, T |- u ≅ v : A] -> [Γ |- u[t..] ≅ v[t'..] : A[t..]]).
  Proof. exact (SubstSingle.typing_subst1 Γ T). Qed.

  Lemma typing_subst2 {Γ A B} :
    [|- Γ] ->
    (forall P a b, [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ,, A,, B |- P] -> [Γ |- P[b .: a ..]])
    × (forall P P' a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] -> [Γ,, A ,, B |- P ≅ P'] -> [Γ |- P[b .: a..] ≅ P'[b' .: a'..]]).
  Proof. exact SubstSingle.typing_subst2. Qed.

  Theorem _stability1 (Γ : context) A A' :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- A ≅ A'] ->
    (forall (T : term), [Γ,, A' |-[de] T] -> [Γ,, A |-[de] T])
    × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> [Γ,, A |-[de] t : T])
    × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> [Γ,, A |-[de] T ≅ T'])
    × (forall (T t u : term),
          [Γ,, A' |-[ de ] t ≅ u : T] -> [Γ,, A |-[de] t ≅ u : T]).
  Proof. intros hA _; exact (SubstStability.stability1 hA). Qed.

End MoreSubst.
