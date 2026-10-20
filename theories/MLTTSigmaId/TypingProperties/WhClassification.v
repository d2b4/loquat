(** Classification of the weak-head normal forms of D2 by their type:
    a weak-head normal term at the universe is a type, at a Π type a
    function, at a Σ type a pair (sig_isPair), at the natural numbers a
    numeral head, at an identity type a reflexivity proof (id_isId), and
    at the empty type or a neutral type a neutral.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/TypeInjectivityConsequences.v at commit
    9ca549d, its section WhClassification and the lemma idElimConv
    after it.

    System: MLTTSigmaId. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, MLTTSigmaId.DeclarativeTyping,
    MLTTSigmaId.DeclarativeInstances, MLTTSigmaId.DeclarativeInduction,
    MLTTSigmaId.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId.TypingProperties.PropertiesDefinition,
    MLTTSigmaId.TypingProperties.ConvCtx,
    MLTTSigmaId.TypingProperties.Boundary,
    MLTTSigmaId.TypingProperties.TypeInjectivity.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId.TypingProperties Require Import WeakDeclarativeInstance
  PropertiesDefinition ConvCtx Boundary TypeInjectivity.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** ** Classification of weak-head normal forms *)

(** Characterizes the possible weak-head normal forms at a given type. *)

Section WhClassification.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma Uterm_isType Γ A :
    [Γ |-[de] A : U] ->
    whnf A ->
    isType A.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try solve [now econstructor].
    all: exfalso.
    all: eapply termGen' in Hty ; cbn in *.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ U] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: try now cbn in Hconv.
  Qed.

  Lemma type_isType Γ A :
    [Γ |-[de] A] ->
    whnf A ->
    isType A.
  Proof.
    intros [] ; refold; cycle -1.
    1: intros; now eapply Uterm_isType.
    all: econstructor.
  Qed.

  Lemma fun_isFun Γ A B t:
    [Γ |-[de] t : tProd A B] ->
    whnf t ->
    isFun t.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try now econstructor.
    all: eapply termGen' in Hty ; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tProd _ _] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma sig_isPair Γ A B t:
    [Γ |-[de] t : tSig A B] ->
    whnf t ->
    isPair t.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try now econstructor.
    all: eapply termGen' in Hty ; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tSig _ _] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma nat_isNat Γ t:
    [Γ |-[de] t : tNat] ->
    whnf t ->
    isNat t.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try now econstructor.
    all: eapply termGen' in Hty ; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tNat] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma empty_isEmpty Γ t:
    [Γ |-[de] t : tEmpty] ->
    whnf t ->
    whne t.
  Proof.
    intros Hty Hwh.
    destruct Hwh ; try easy.
    all: eapply termGen' in Hty ; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tEmpty] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma id_isId Γ t {A x y} :
    [Γ |-[de] t : tId A x y] ->
    whnf t ->
    isId t.
  Proof.
    intros Hty wh; destruct wh.
    all: try now econstructor.
    all: eapply termGen' in Hty; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy; subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tId _ _ _] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end; try econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma neutral_isNeutral Γ A t :
    [Γ |-[de] t : A] ->
    whne A ->
    whnf t ->
    whne t.
  Proof.
    intros (?&Hgen&Hconv)%termGen' HwA Hwh.
    set (iA := NeType HwA).
    destruct Hwh ; cbn in * ; try easy.
    all: exfalso.
    all: prod_hyp_splitter.
    all: subst.
    all: unshelve eapply ty_conv_inj in Hconv ; tea.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma isType_ty Γ T t :
    [Γ |-[de] t : T] ->
    isType t ->
    isCanonical t ->
    [Γ |-[de] U ≅ T].
  Proof.
    intros Hty HisT Hcan.
    all: inversion HisT ; subst ; clear HisT ; cycle -1.
    1: now edestruct can_whne_exclusive.
    all: eapply termGen' in Hty as (?&[]&?); subst.
    all: eassumption.
  Qed.

End WhClassification.

(** Two neutral eliminations by J whose proofs share a type have
    convertible arguments. *)
Lemma idElimConv {Γ A x P hr y e A' x' P' hr' e' y' T A'' x'' y''}
  `{!TypingSubst de} `{!TypeConstructorsInj de}:
  well_typed (ta := de) Γ (tIdElim A x P hr y e) ->
  well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
  (forall T', [Γ |-[de] e : T'] -> [Γ |-[de] T ≅ T']) ->
  (forall T', [Γ |-[de] e' : T'] -> [Γ |-[de] T ≅ T']) ->
  [Γ |-[de] T ≅ tId A'' x'' y''] ->
  whnf T ->
  ∑ AT xT yT,
  [× T = tId AT xT yT,
    [Γ |-[de] A ≅ A'], [Γ |-[de] A ≅ AT], [Γ |-[de] A ≅ A''],
    [Γ |-[de] x ≅ x' : A], [Γ |-[de] x ≅ xT : A], [Γ |-[de] x ≅ x'' : A],
    [Γ |-[de] y ≅ y' : A], [Γ |-[de] y ≅ yT : A] & [Γ |-[de] y ≅ y'' : A]].
Proof.
  intros [? [? [[-> ????? he]]]%termGen'] [? [? [[-> ????? he']]]%termGen'] hty hty' htyconv ?.
  specialize (hty _ he) as (?&?&?&[-> ])%conv_id_r.
  2: now eapply type_isType ; boundary.
  specialize (hty' _ he') as []%id_ty_inj ; tea.
  eapply id_ty_inj in htyconv as [].
  do 3 eexists ; split.
  1: reflexivity.
  - etransitivity ; now symmetry.
  - now symmetry.
  - etransitivity ; now symmetry.
  - etransitivity ; symmetry ; tea ; symmetry ; now econstructor.
  - now symmetry.
  - etransitivity ; symmetry ; tea ; symmetry ; now econstructor.
  - etransitivity ; symmetry ; tea ; symmetry ; now econstructor.
  - now symmetry.
  - etransitivity ; symmetry ; tea ; symmetry ; now econstructor.
Qed.
