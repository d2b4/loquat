(** Injectivity and no-confusion of the type constructors of D2-W, and
    completeness of type reduction for conversion to a weak-head normal
    type, both from the fundamental lemma.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section TypeConstructors and the instances RedCompleteLogRel and
    TypeConstructorsInjLogRel, exported here instead of local.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity, MLTTSigmaId_WeakJ.Validity.Escape,
    MLTTSigmaId_WeakJ.Fundamental.Definitions,
    MLTTSigmaId_WeakJ.Fundamental.Fundamental.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeBoundaries
  WeakDeclarativeInstance PropertiesDefinition.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Escape.
From Loquat.MLTTSigmaId_WeakJ.Fundamental Require Import Definitions Fundamental.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingData.

(** ** Injectivity of type constructors *)

Section TypeConstructors.

  Import WeakDeclarativeTypingProperties WeakDeclarativeTypingData.

  Lemma _red_ty_complete_l (Γ : context) (T T' : term) :
    isType T ->
    [Γ |- T ≅ T'] ->
    ∑ T'', [Γ |- T' ⤳* T''] × isType T''.
  Proof.
    intros * tyT Hconv.
    eapply Fundamental in Hconv as [HΓ Hconv].
    pose proof (whredtyR (redValidTy Hconv)) as [].
    eexists; split; [gtyping| tea].
  Qed.

  Lemma _red_ty_complete_r (Γ : context) (T T' : term) :
    isType T' ->
    [Γ |- T ≅ T'] ->
    ∑ T'', [Γ |- T ⤳* T''] × isType T''.
  Proof.
    intros ? Hconv.
    symmetry in Hconv.
    now eapply _red_ty_complete_l in Hconv.
  Qed.

  Lemma type_hd_view_irr {Γ T0 T0' T1 T1'}
    (nfT0 : isType T0) (nfT0' : isType T0') (nfT1 : isType T1) (nfT1' : isType T1') :
    T0 = T1 -> T0' = T1' -> type_hd_view Γ nfT0 nfT0' -> type_hd_view Γ nfT1 nfT1'.
  Proof.
    intros ??.
    enough (h : type_hd_view Γ nfT0 nfT0' = type_hd_view Γ nfT1 nfT1')
    by now rewrite h.
    subst; f_equal; apply isType_uniq.
  Qed.

  Lemma _ty_conv_inj : forall (Γ : context) (T T' : term) (nfT : isType T) (nfT' : isType T'),
    [Γ |- T ≅ T'] ->
    type_hd_view Γ nfT nfT'.
  Proof.
    intros * Hconv.
    assert (wfΓ : [|- Γ]) by gtyping.
    eapply Fundamental in Hconv as [HΓ Hconv].
    eapply redValidTy in Hconv.
    eapply (type_hd_view_irr (whredtyL Hconv).(tyred_whnf_isType) (whredtyR Hconv).(tyred_whnf_isType)).
    1,2: symmetry ; now eapply whredty_whnf, isType_whnf.
    clear nfT nfT' HΓ; remember one as l eqn: e; revert e wfΓ.
    caseLR Hconv; cbn; try easy.
    - intros [] _ _; gtyping.
    - intros RΠ _ ?; split. 1: now destruct RΠ.
      now unshelve eapply escapeEq, (instKripkeFamConv _ RΠ.(PolyRed.posRed)).
    - intros RΣ _ ?; split. 1: now destruct RΣ.
      now unshelve eapply escapeEq, (instKripkeFam _ RΣ.(PolyRed.posRed)).
    - intros [] _ _; escape; now split.
  Qed.
End TypeConstructors.

#[export, refine] Instance RedCompleteLogRel : TypeReductionComplete de := {}.
Proof.
  all: intros ; eauto using _red_ty_complete_l, _red_ty_complete_r.
Qed.

#[export, refine] Instance TypeConstructorsInjLogRel : TypeConstructorsInj de := {}.
Proof.
  intros.
  now apply _ty_conv_inj.
Qed.
