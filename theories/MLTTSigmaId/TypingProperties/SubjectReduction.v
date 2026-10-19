(** Subject reduction for D2: a well-typed term is convertible to, and
    so typed-reduces to, every term it reduces to, and likewise for
    types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/TypeInjectivityConsequences.v at commit
    9ca549d, its section SubjectReduction. The corollaries after the section, which fill
    in the instances from the logical relation, are written here.

    System: MLTTSigmaId. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, MLTTSigmaId.DeclarativeTyping,
    MLTTSigmaId.DeclarativeInstances, MLTTSigmaId.DeclarativeInduction,
    MLTTSigmaId.TypingProperties.DeclarativeProperties,
    MLTTSigmaId.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId.TypingProperties.PropertiesDefinition,
    MLTTSigmaId.TypingProperties.SubstConsequences,
    MLTTSigmaId.TypingProperties.Boundary,
    MLTTSigmaId.TypingProperties.ConvCtx,
    MLTTSigmaId.TypingProperties.TypeInjectivity,
    MLTTSigmaId.TypingProperties.Substitution,
    MLTTSigmaId.TypingProperties.TypeConstructors, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance PropertiesDefinition
  SubstConsequences Boundary ConvCtx TypeInjectivity.
From Loquat.MLTTSigmaId.TypingProperties Require Substitution TypeConstructors.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** ** Subject reduction *)

Section SubjectReduction.

  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Theorem subject_reduction_one Γ A t t' :
      [Γ |- t : A] ->
      [t ⤳ t'] ->
      [Γ |- t ≅ t' : A].
  Proof.
    intros Hty Hred.
    induction Hred in Hty, A |- *.
    - apply termGen' in Hty as (?&((?&?&[-> Hty])&Heq)).
      apply termGen' in Hty as (?&((?&[->])&Heq')).
      eapply prod_ty_inj in Heq' as [? HeqB].
      econstructor.
      1: econstructor ; gen_typing.
      etransitivity ; tea.
      eapply typing_subst1 ; tea.
      now econstructor.
    - apply termGen' in Hty as (?&((?&?&[->])&Heq)).
      econstructor ; tea.
      econstructor.
      + now eapply IHHred.
      + now econstructor.
    - apply termGen' in Hty as [?[[->]?]].
      econstructor; tea.
      econstructor.
      1-3: now econstructor.
      now eapply IHHred.
    - apply termGen' in Hty as [?[[->]?]].
      now do 2 econstructor.
    - apply termGen' in Hty as [?[[-> ???(?&[->]&?)%termGen']?]].
      now do 2 econstructor.
    - apply termGen' in Hty as [?[[->]?]].
      econstructor ; tea.
      econstructor.
      1: now econstructor.
      now eapply IHHred.
    - apply termGen' in Hty as [? [[?[?[->]]]]].
      eapply TermConv; tea ; refold.
      now econstructor.
    - apply termGen' in Hty as [?[[?[?[-> h]]]]].
      apply termGen' in h as [?[[->] u]].
      destruct (sig_ty_inj _ _ _ _ _ u).
      eapply TermConv; refold.
      1: econstructor ; tea.
      now etransitivity.
    - apply termGen' in Hty as [? [[?[?[->]]]]].
      eapply TermConv; tea ; refold.
      now econstructor.
    - apply termGen' in Hty as [?[[?[?[-> h]]]]].
      apply termGen' in h as [?[[->] u]].
      destruct (sig_ty_inj _ _ _ _ _ u).
      assert [Γ |- B[(tFst (tPair A0 B a b))..] ≅ A].
      1:{ etransitivity; tea. eapply typing_subst1; tea.
        eapply TermConv; refold. 2: now symmetry.
        eapply TermRefl; refold; gen_typing.
      }
      eapply TermConv; tea; refold.
      now econstructor.
    - apply termGen' in Hty as [? [[-> ????? h]]].
      apply termGen' in h as [? [[->] h']].
      pose proof h' as []%id_ty_inj.
      econstructor; tea.
      econstructor; tea.
      + now econstructor.
      + now econstructor.
      + eapply TermConv; refold; [etransitivity; tea|]; now symmetry.
      + eapply TermConv; refold; now symmetry.
    - apply termGen' in Hty as [? [[-> ????? h]]].
      econstructor; tea; econstructor; tea.
      all: now first [eapply TypeRefl |eapply TermRefl| eauto].
  Qed.

  Theorem subject_reduction_one_type Γ A A' :
    [Γ |- A] ->
    [A ⤳ A'] ->
    [Γ |- A ≅ A'].
  Proof.
    intros Hty Hred.
    destruct Hred.
    all: inversion Hty ; subst ; clear Hty ; refold.
    all: econstructor.
    all: eapply subject_reduction_one ; tea.
    all: now econstructor.
  Qed.

  Theorem subject_reduction Γ t t' A :
    [Γ |- t : A] ->
    [t ⤳* t'] ->
    [Γ |- t ⤳* t' : A].
  Proof.
    intros Hty Hr; split ; refold.
    - assumption.
    - assumption.
    - induction Hr.
      + now constructor.
      + eapply subject_reduction_one in o ; tea.
        etransitivity ; tea.
        eapply IHHr.
        now boundary.
  Qed.

  Theorem subject_reduction_type Γ A A' :
  [Γ |- A] ->
  [A ⤳* A'] ->
  [Γ |- A ⤳* A'].
  Proof.
    intros Hty Hr; split; refold.
    - assumption.
    - assumption.
    - induction Hr.
      + now constructor.
      + eapply subject_reduction_one_type in o ; tea.
        etransitivity ; tea.
        eapply IHHr.
        now boundary.
  Qed.

  Corollary subject_reduction_raw Γ t t' A :
    [t ⤳* t'] ->
    [Γ |-[de] t : A] ->
    [Γ |-[de] t' : A].
  Proof.
  eintros Hty ?%subject_reduction ; tea.
  boundary.
  Qed.

  Corollary subject_reduction_raw_ty Γ A A' :
    [A ⤳* A'] ->
    [Γ |-[de] A] ->
    [Γ |-[de] A'].
  Proof.
  eintros Hty ?%subject_reduction_type ; tea.
  boundary.
  Qed.

  Corollary conv_red_l Γ A A' A'' : [Γ |-[de] A' ≅ A''] -> [A' ⤳* A] -> [Γ |-[de] A ≅ A''].
  Proof.
    intros Hconv **.
    etransitivity ; tea.
    symmetry.
    eapply RedConvTyC, subject_reduction_type ; tea.
    boundary.
  Qed.

End SubjectReduction.


(** ** Subject reduction, closed *)

(** The instances of [TypingSubst] and [TypeConstructorsInj] come from
    the logical relation. *)

Import Substitution TypeConstructors.

Theorem subject_reduction_closed Γ t t' A :
  [Γ |-[de] t : A] ->
  [t ⤳* t'] ->
  [Γ |-[de] t ⤳* t' : A].
Proof. now apply subject_reduction. Qed.

Theorem subject_reduction_type_closed Γ A A' :
  [Γ |-[de] A] ->
  [A ⤳* A'] ->
  [Γ |-[de] A ⤳* A'].
Proof. now apply subject_reduction_type. Qed.
