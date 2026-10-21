(** Stability of the declarative judgments of D5 under context
    conversion, with the well-formedness of the contexts as premises:
    D5's boundary lemmas for conversions are [inhabited] statements, so
    the premises stand in for them and the results stay derivations.
    Also reflexivity and symmetry of context conversion, the conversion
    of the last type of a context, and the type of the successor case
    of the recursor. The versions without the premises, as [inhabited]
    statements, are in MLTTTarget.TypingProperties.ConvCtx.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d,
    ctx_refl, conv_well_subst1, _stability1 and _conv_well_subst and
    its sections Stability and ElimSuccHyp, as adapted for D2 in
    MLTTSigmaId.TypingProperties.SubstConsequences and
    MLTTSigmaId.TypingProperties.Stability; here they follow from D5's
    substitution theorem, by induction on derivations, so they take no
    class of properties as a parameter.

    The file is D3's MLTTUniverses.TypingProperties.Stability,
    unchanged but for its imports, which give D5's judgments.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.SubstitutionBasics,
    MLTTTarget.TypingProperties.SubstitutionPremises,
    MLTTTarget.TypingProperties.Substitution, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance SubstitutionBasics
  SubstitutionPremises Substitution.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** The identity substitution between convertible contexts *)

Lemma ctx_refl Γ :
  [|- Γ] ->
  [|- Γ ≅ Γ].
Proof.
  induction 1.
  all: constructor; tea.
  now econstructor.
Qed.

Lemma _conv_well_subst (Γ Δ : context) :
  [|- Γ] ->
  [ |- Γ ≅ Δ] ->
  [Γ |-s tRel : Δ].
Proof.
  intros HΓ.
  induction 1 as [| * ? HA] in HΓ |- *.
  - now econstructor.
  - assert [Γ |- A] by now inversion HΓ.
    assert [|- Γ] by now inversion HΓ.
    econstructor ; tea.
    + eapply well_subst_ext, well_subst_up ; eauto.
      reflexivity.
    + eapply wfTermConv.
      1: econstructor; [gen_typing| now econstructor].
      rewrite <- rinstInst'_term; do 2 erewrite <- wk1_ren_on.
      now eapply typing_wk.
Qed.

Lemma conv_well_subst1 (Γ : context) A A' :
  [Γ |- A] ->
  [Γ |- A ≅ A'] ->
  [Γ,, A |-s tRel : Γ,, A'].
Proof.
  intros HA Hconv.
  eapply _conv_well_subst.
  1: gen_typing.
  constructor; tea.
  eapply ctx_refl; gen_typing.
Qed.

(** ** Stability *)

Section Stability.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A].
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t : A].
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].

  Theorem _stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    destruct typing_subst as (_ & hty & htm & htyeq & htmeq).
    red; prod_splitter; intros Γ * Hty; red.
    1: easy.
    all: intros Δ hΔ Hconv; eapply _conv_well_subst in Hconv ; tea.
    4: eapply htmeq in Hty.
    3: eapply htyeq in Hty.
    2: eapply htm in Hty.
    1: eapply hty in Hty.
    all: unfold SbTy, SbTm, SbTyEq, SbTmEq in Hty; specialize (Hty Δ tRel hΔ Hconv).
    all: repeat (rewrite idSubst_term in Hty ; [..|reflexivity]).
    all: eassumption.
  Qed.

  Definition _convCtxSym {Γ Δ} : [|- Δ] -> [|- Γ] -> [|- Δ ≅ Γ] -> [|- Γ ≅ Δ].
  Proof.
    induction 3.
    all: constructor; inversion H; inversion H0; subst; refold.
    1: now eauto.
    eapply _stability ; tea.
    1: now symmetry.
    now eauto.
  Qed.

End Stability.

(** Changing the last type of a context to a convertible one. *)
Theorem _stability1 (Γ : context) A A' :
  [Γ |- A] ->
  [Γ |- A ≅ A'] ->
  (forall (T : term), [Γ,, A' |-[de] T] -> [Γ,, A |-[de] T])
  × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> [Γ,, A |-[de] t : T])
  × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> [Γ,, A |-[de] T ≅ T'])
  × (forall (T t u : term),
        [Γ,, A' |-[ de ] t ≅ u : T] -> [Γ,, A |-[de] t ≅ u : T]).
Proof.
  intros HA Hconv.
  destruct typing_subst as (_ & hty & htm & htyeq & htmeq).
  eapply conv_well_subst1 in Hconv ; tea.
  assert [|- Γ,, A] by gen_typing.
  repeat match goal with |- _ × _ => split end.
  all: intros * Hty.
  4: eapply htmeq in Hty.
  3: eapply htyeq in Hty.
  2: eapply htm in Hty.
  1: eapply hty in Hty.
  all: unfold SbTy, SbTm, SbTyEq, SbTmEq in Hty; specialize (Hty _ tRel ltac:(eassumption) Hconv).
  all: repeat (rewrite idSubst_term in Hty ; [..|reflexivity]).
  all: eassumption.
Qed.

(** ** The successor case of the recursor *)

Lemma elimSuccHyp_well_subst Γ :
  [|- Γ] ->
  [Γ,, tNat |-s ((tSucc (tRel 0)) .: (↑ >> tRel)) : Γ,, tNat].
Proof.
  intros HΓ.
  econstructor.
  - bsimpl.
    eapply well_subst_ext.
    2: eapply well_subst_up.
    3: eapply id_subst ; tea.
    2: now econstructor.
    now bsimpl.
  - cbn.
    econstructor.
    eapply typing_meta_conv.
    1: now do 2 econstructor ; tea ; econstructor.
    reflexivity.
Qed.

Lemma elimSuccHypTy_ty Γ P :
  [|- Γ] ->
  [Γ,, tNat |- P] ->
  [Γ |-[ de ] elimSuccHypTy P].
Proof.
  intros HΓ HP.
  destruct typing_subst as (_ & hty & _).
  unfold elimSuccHypTy.
  econstructor.
  1: now econstructor.
  eapply wft_simple_arr.
  1: now eapply HP.
  eapply hty ; eauto.
  1: gen_typing.
  now eapply elimSuccHyp_well_subst.
Qed.

Lemma elimSuccHypTy_conv Γ P P' :
  [|- Γ] ->
  [Γ,, tNat |- P] ->
  [Γ,, tNat |- P ≅ P' ] ->
  [Γ |- elimSuccHypTy P ≅ elimSuccHypTy P'].
Proof.
  intros HΓ HP HPP'.
  destruct typing_subst as (_ & _ & _ & htyeq & _).
  unfold elimSuccHypTy.
  constructor.
  2: constructor.
  1-2: now constructor.
  eapply convty_simple_arr; tea.
  eapply htyeq ; tea.
  1: gen_typing.
  now eapply elimSuccHyp_well_subst.
Qed.
