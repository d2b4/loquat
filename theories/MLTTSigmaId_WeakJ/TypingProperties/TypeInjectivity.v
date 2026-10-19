(** Consequences of the injectivity of the type constructors of D2-W: a
    type convertible to the universe, the natural numbers, the empty
    type, a Π type, a Σ type or an identity type reduces to one, with
    convertible arguments. The file is over 250 lines and stays whole, as one
    subject.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/TypeInjectivityConsequences.v at commit
    9ca549d, its first section TypeConstructors.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance PropertiesDefinition.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** ** Direct consequences of type constructors injectivity *)
(** Various specialized and easy-to-use versions of the general theorem. *)

Section TypeConstructors.
  Context `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Corollary conv_univ_l Γ T :
    isType T ->
    [Γ |- U ≅ T] ->
    T = U.
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    now destruct nfT, Hconv.
  Qed.

  Corollary red_compl_univ_l Γ T :
    [Γ |- U ≅ T] ->
    [Γ |- T ⤳* U].
  Proof.
    intros [? [T' []]%red_ty_complete_l]%dup.
    2: now gen_typing.
    enough (T' = U) as -> by easy.
    eapply conv_univ_l ; eauto.
    etransitivity ; [eassumption|now eapply RedConvTyC].
  Qed.

  Corollary conv_univ_r Γ T :
    isType T ->
    [Γ |- T ≅ U ] ->
    T = U.
  Proof.
    intros.
    eapply conv_univ_l ; eauto.
    now symmetry.
  Qed.

  Corollary red_compl_univ_r Γ T :
    [Γ |- T ≅ U] ->
    [Γ |- T ⤳* U].
  Proof.
    intros.
    eapply red_compl_univ_l.
    now symmetry.
  Qed.

  Corollary conv_nat_l Γ T :
    isType T ->
    [Γ |- tNat ≅ T] ->
    T = tNat.
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    now destruct nfT, Hconv.
  Qed.

  Corollary red_compl_nat_l Γ T :
    [Γ |- tNat ≅ T] ->
    [Γ |- T ⤳* tNat].
  Proof.
    intros [? [T' []]%red_ty_complete_l]%dup.
    2: now gen_typing.
    enough (T' = tNat) as -> by easy.
    eapply conv_nat_l ; eauto.
    etransitivity ; [eassumption|now eapply RedConvTyC].
  Qed.

  Corollary conv_nat_r Γ T :
    isType T ->
    [Γ |- T ≅ tNat] ->
    T = tNat.
  Proof.
    intros.
    eapply conv_nat_l ; eauto.
    now symmetry.
  Qed.

  Corollary red_compl_nat_r Γ T :
    [Γ |- T ≅ tNat] ->
    [Γ |- T ⤳* tNat].
  Proof.
    intros.
    eapply red_compl_nat_l.
    now symmetry.
  Qed.

  Corollary conv_empty_l Γ T :
    isType T ->
    [Γ |- tEmpty ≅ T] ->
    T = tEmpty.
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    now destruct nfT, Hconv.
  Qed.

  Corollary red_compl_empty_l Γ T :
    [Γ |- tEmpty ≅ T] ->
    [Γ |- T ⤳* tEmpty].
  Proof.
    intros [? [T' []]%red_ty_complete_l]%dup.
    2: now gen_typing.
    enough (T' = tEmpty) as -> by easy.
    eapply conv_empty_l ; eauto.
    etransitivity ; [eassumption|now eapply RedConvTyC].
  Qed.

  Corollary conv_empty_r Γ T :
    isType T ->
    [Γ |- T ≅ tEmpty] ->
    T = tEmpty.
  Proof.
    intros.
    eapply conv_empty_l ; eauto.
    now symmetry.
  Qed.

  Corollary red_compl_empty_r Γ T :
    [Γ |- T ≅ tEmpty] ->
    [Γ |- T ⤳* tEmpty].
  Proof.
    intros.
    eapply red_compl_empty_l.
    now symmetry.
  Qed.

  Corollary prod_ty_inj Γ A B  A' B' :
    [Γ |- tProd A B ≅ tProd A' B'] ->
    [Γ |- A' ≅ A] × [Γ,, A' |- B ≅ B'].
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    now eassumption.
  Qed.

  Corollary conv_prod_l Γ A B T :
    isType T ->
    [Γ |- tProd A B ≅ T] ->
    ∑ A' B', [× T = tProd A' B', [Γ |- A' ≅ A] & [Γ,, A' |- B ≅ B']].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    eauto.
  Qed.

  Corollary red_compl_prod_l Γ A B T :
    [Γ |- tProd A B ≅ T] ->
    ∑ A' B', [× [Γ |- T ⤳* tProd A' B'], [Γ |- A' ≅ A] & [Γ,, A' |- B ≅ B']].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_l]%dup.
    2: now gen_typing.
    assert [Γ |- tProd A B ≅ T'] as Hconv by
      (etransitivity ; [eassumption|now eapply RedConvTyC]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary conv_prod_r Γ A B T :
    isType T ->
    [Γ |- T ≅ tProd A B] ->
    ∑ A' B', [× T = tProd A' B', [Γ |- A ≅ A'] & [Γ,, A |- B' ≅ B]].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    eauto.
  Qed.

  Corollary red_compl_prod_r Γ A B T :
    [Γ |- T ≅ tProd A B] ->
    ∑ A' B', [× [Γ |- T ⤳* tProd A' B'], [Γ |- A ≅ A'] & [Γ,, A |- B' ≅ B]].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_r]%dup.
    2: now gen_typing.
    assert [Γ |- T' ≅ tProd A B] as Hconv by
      (etransitivity ; [now eapply TypeSym, RedConvTyC|eassumption]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary sig_ty_inj Γ A B  A' B' :
    [Γ |- tSig A B ≅ tSig A' B'] ->
    [Γ |- A ≅ A'] × [Γ,, A |- B ≅ B'].
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    now eassumption.
  Qed.

  Corollary conv_sig_l Γ A B T :
    isType T ->
    [Γ |- tSig A B ≅ T] ->
    ∑ A' B', [× T = tSig A' B', [Γ |- A ≅ A'] & [Γ,, A |- B ≅ B']].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    eauto.
  Qed.

  Corollary red_compl_sig_l Γ A B T :
    [Γ |- tSig A B ≅ T] ->
    ∑ A' B', [× [Γ |- T ⤳* tSig A' B'], [Γ |- A ≅ A'] & [Γ,, A |- B ≅ B']].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_l]%dup.
    2: now gen_typing.
    assert [Γ |- tSig A B ≅ T'] as Hconv by
      (etransitivity ; [eassumption|now eapply RedConvTyC]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary conv_sig_r Γ A B T :
    isType T ->
    [Γ |- T ≅ tSig A B] ->
    ∑ A' B', [× T = tSig A' B', [Γ |- A' ≅ A] & [Γ,, A' |- B' ≅ B]].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    eauto.
  Qed.

  Corollary red_compl_sig_r Γ A B T :
    [Γ |- T ≅ tSig A B] ->
    ∑ A' B', [× [Γ |- T ⤳* tSig A' B'], [Γ |- A' ≅ A] & [Γ,, A' |- B' ≅ B]].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_r]%dup.
    2: now gen_typing.
    assert [Γ |- T' ≅ tSig A B] as Hconv by
      (etransitivity ; [now eapply TypeSym, RedConvTyC|eassumption]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary id_ty_inj {Γ A A' x x' y y'} :
    [Γ |- tId A x y ≅ tId A' x' y'] ->
    [× [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]].
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    now eassumption.
  Qed.

  Corollary conv_id_l Γ A x y T :
    isType T ->
    [Γ |- tId A x y ≅ T] ->
    ∑ A' x' y', [× T = tId A' x' y', [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    repeat esplit ; eauto.
  Qed.

  Corollary red_compl_id_l Γ A x y T :
    [Γ |- tId A x y ≅ T] ->
    ∑ A' x' y', [× [Γ |- T ⤳* tId A' x' y'], [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_l]%dup.
    2: now gen_typing.
    assert [Γ |- tId A x y ≅ T'] as Hconv by
      (etransitivity ; [eassumption|now eapply RedConvTyC]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv.
    do 3 eexists ; split.
    all: eassumption.
  Qed.

  Corollary conv_id_r Γ A x y T :
    isType T ->
    [Γ |- T ≅ tId A x y] ->
    ∑ A' x' y', [× T = tId A' x' y', [Γ |- A' ≅ A], [Γ |- x' ≅ x : A] & [Γ |- y' ≅ y : A]].
  Proof.
    intros ? Hconv.
    symmetry in Hconv.
    eapply conv_id_l in Hconv as (?&?&?&[->]) ; eauto.
    do 3 eexists ; now split.
  Qed.

  Corollary red_compl_id_r Γ A x y T :
    [Γ |- T ≅ tId A x y] ->
    ∑ A' x' y', [× [Γ |- T ⤳* tId A' x' y'], [Γ |- A' ≅ A], [Γ |- x' ≅ x : A] & [Γ |- y' ≅ y : A]].
  Proof.
    intros hconv.
    symmetry in hconv.
    eapply red_compl_id_l in hconv as (?&?&?&[]).
    do 3 eexists ; now split.
  Qed.

End TypeConstructors.
