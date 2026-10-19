(** The invariants of the algorithmic conversion of the neutral
    eliminators of D2, the recursor and the eliminator of
    the empty type, and of the rule that reduces the type of a neutral
    conversion, as in MLTTSigmaId.Algorithmic.ConvInvariants; those of
    projections and J are in MLTTSigmaId.Algorithmic.ConvInvariantsSigId.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/Bundled.v at commit 9ca549d, its section
    Invariants from neuNatElimCong_prem0 to neuConvRed_concl, without
    the cases of projections and J.

    System: MLTTSigmaId. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, MLTTSigmaId.DeclarativeTyping,
    MLTTSigmaId.DeclarativeInstances, MLTTSigmaId.DeclarativeInduction,
    MLTTSigmaId.TypingProperties.DeclarativeProperties,
    MLTTSigmaId.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId.TypingProperties.PropertiesDefinition,
    MLTTSigmaId.TypingProperties.SubstConsequences,
    MLTTSigmaId.TypingProperties.Stability,
    MLTTSigmaId.TypingProperties.Boundary,
    MLTTSigmaId.TypingProperties.ConvCtx,
    MLTTSigmaId.TypingProperties.TypeInjectivity,
    MLTTSigmaId.TypingProperties.SubjectReduction,
    MLTTSigmaId.TypingProperties.NeutralConv,
    MLTTSigmaId.TypingProperties.NeutralConvPER,
    MLTTSigmaId.TypingProperties.DeclarativeInstance, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition
  SubstConsequences Stability Boundary ConvCtx TypeInjectivity
  SubjectReduction NeutralConv NeutralConvPER DeclarativeInstance.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingProperties.

Set Universe Polymorphism.

(** ** Conversion of neutral eliminators *)

Section ElimInvariants.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma neuNatElimCong_prem0  (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    well_typed (ta := de) Γ (tNatElim P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim P' hz' hs' n') ->
    well_typed (ta := de) Γ n × well_typed (ta := de) Γ n'.
  Proof.
    intros * [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuNatElimCong_prem1 (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    [Γ |-[ de ] n ~ n' : tNat] ->
    well_typed (ta := de) Γ (tNatElim P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim P' hz' hs' n') ->
    [Γ,, tNat |-[ de ] P] × [Γ,, tNat |-[ de ] P'].
  Proof.
    intros * ? [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now split.
  Qed.

  Lemma neuNatElimCong_prem2 (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    [Γ |-[ de ] n ~ n' : tNat] ->
    [Γ,, tNat |-[ de ] P ≅ P'] ->
    well_typed (ta := de) Γ (tNatElim P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim P' hz' hs' n') ->
    [Γ |-[ de ] hz : P[tZero..]] × [Γ |-[ de ] hz' : P[tZero..]].
  Proof.
    intros * ? HP [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split.
    1: eassumption.
    econstructor ; tea.
    symmetry.
    eapply typing_subst1 ; tea.
    gen_typing.
  Qed.

  Lemma neuNatElimCong_prem3 (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    [Γ |-[ de ] n ~ n' : tNat] ->
    [Γ,, tNat |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hz ≅ hz' : P[tZero..]] ->
    well_typed (ta := de) Γ (tNatElim P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim P' hz' hs' n') ->
    [Γ |-[ de ] hs : elimSuccHypTy P] × [Γ |-[ de ] hs' : elimSuccHypTy P].
  Proof.
    intros * ? HP _ [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split.
    1: eassumption.
    econstructor ; tea.
    symmetry.
    eapply elimSuccHypTy_conv.
    all: gen_typing.
  Qed.

  Lemma neuNatElimCong_concl (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    [Γ |-[ de ] n ~ n' : tNat] ->
    [Γ,, tNat |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hz ≅ hz' : P[tZero..]] ->
    [Γ |-[ de ] hs ≅ hs' : elimSuccHypTy P] ->
    well_typed (ta := de) Γ (tNatElim P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim P' hz' hs' n') ->
    [Γ |-[ de ] tNatElim P hz hs n ~ tNatElim P' hz' hs' n' : P[n..]].
  Proof.
    intros * ? HP ? ? [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuEmptyElimCong_prem0 (Γ : context) (P P' e e' : term) :
    well_typed (ta := de) Γ (tEmptyElim P e) × well_typed (ta := de) Γ (tEmptyElim P' e') ->
    well_typed (ta := de) Γ e × well_typed (ta := de) Γ e'.
  Proof.
    intros * [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuEmptyElimCong_prem1 (Γ : context) (P P' e e' : term) :
    [Γ |-[ de ] e ~ e' : tEmpty] ->
    well_typed (ta := de) Γ (tEmptyElim P e) × well_typed (ta := de) Γ (tEmptyElim P' e') ->
    [Γ,, tEmpty |-[ de ] P] × [Γ,, tEmpty |-[ de ] P'].
  Proof.
    intros * ? [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now split.
  Qed.

  Lemma neuEmptyElimCong_concl (Γ : context) (P P' e e' : term) :
    [Γ |-[ de ] e ~ e' : tEmpty] ->
    [Γ,, tEmpty |-[ de ] P ≅ P'] ->
    well_typed (ta := de) Γ (tEmptyElim P e) × well_typed (ta := de) Γ (tEmptyElim P' e') ->
    [Γ |-[ de ] tEmptyElim P e ~ tEmptyElim P' e' : P[e..]].
  Proof.
    intros * ? HP [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuConvRed_prem0 (Γ : context) (m n : term) :
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n.
  Proof.
    easy.
  Qed.

  Lemma neuConvRed_concl (Γ : context) (m n A A' : term) :
    [Γ |-[ de ] m ~ n : A] ->
    [A ⤳* A'] ->
    whnf A' ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n ->
    [Γ |-[ de ] m ~ n : A'].
  Proof.
    eintros * ? ?%subject_reduction_type%reddecl_conv ? [] ; refold.
    2: boundary.
    now econstructor.
  Qed.

End ElimInvariants.
