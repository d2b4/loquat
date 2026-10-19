(** Declarative neutral conversion of the MLTT core is a partial
    equivalence, and it determines the types of its sides up to
    conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NeutralConvProperties.v at commit
    9ca549d, its section NeuConvProperties from conv_neu_sym, without
    the cases of projections and J.

    System: MLTT. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.DeclarativeInduction,
    MLTT.TypingProperties.DeclarativeProperties,
    MLTT.TypingProperties.DeclarativeBoundaries,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.SubstConsequences,
    MLTT.TypingProperties.Stability, MLTT.TypingProperties.Boundary,
    MLTT.TypingProperties.ConvCtx, MLTT.TypingProperties.TypeInjectivity,
    MLTT.TypingProperties.NeutralConv, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Stability
  Boundary ConvCtx TypeInjectivity NeutralConv.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingData.

(** ** Neutral conversion is a partial equivalence *)

Section NeuConvPER.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma conv_neu_sym Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- n ~ m : A].
  Proof.
    induction 1 ; cbn in * ; refold.

    - now econstructor.

    - assert [Γ |- a' ≅ a : A] by now eapply TermSym.
      econstructor.
      1: econstructor ; eauto.
      eapply typing_subst1 ; eauto.
      constructor.
      eapply prod_ty_inv.
      eauto using conv_neu_sound with boundary.

    - econstructor.
      1: econstructor ; eauto.
      + now eapply TypeSym.
      + econstructor.
        1: now eapply TermSym.
        eapply typing_subst1 ; tea.
        do 2 constructor.
        boundary.
      + eapply TermConv ; refold.
        1: now eapply TermSym.
        eapply elimSuccHypTy_conv ; boundary.
      + eapply TypeSym, typing_subst1 ; eauto using conv_neu_sound.

    - econstructor.
      1: econstructor ; eauto.
      + now eapply TypeSym.
      + eapply TypeSym, typing_subst1 ; eauto using conv_neu_sound.

    - econstructor ; eauto.

  Qed.

  Lemma conv_neu_typing Γ T T' n n' :
    [Γ |- n ~ n' : T] ->
    [Γ |- n' : T'] ->
    [Γ |- T ≅ T'].
  Proof.
    intros Hconv Hty.
    induction Hconv in T', Hty |- *.

    - eapply termGen' in Hty as [? [[]]].
      prod_hyp_splitter ; subst.
      eapply in_ctx_inj in i ; [..|eassumption] ; subst.
      assumption.

    - eapply termGen' in Hty as [? [(?&?&[-> []%IHHconv%prod_ty_inj])]].
      eapply TypeTrans ; tea.
      eapply typing_subst1.
      2: eassumption.
      econstructor ; eauto.
      now eapply TypeSym.

    - eapply termGen' in Hty as [? [[->]]].
      eapply TypeTrans ; tea.
      eapply typing_subst1 ; tea.
      now eapply conv_neu_sound.

    - eapply termGen' in Hty as [? [[->]]].
      eapply TypeTrans ; tea.
      eapply typing_subst1 ; tea.
      now eapply conv_neu_sound.

    - eapply TypeTrans ; refold ; eauto.
      now eapply TypeSym.

  Qed.

  Corollary conv_neu_typing_unique Γ T n n' :
    [Γ |- n ~ n' : T] ->
    [× [Γ |-[ de ] n ≅ n' : T],
      forall T' : term, [Γ |-[ de ] n : T'] -> [Γ |-[ de ] T ≅ T']
      & forall T' : term, [Γ |-[ de ] n' : T'] -> [Γ |-[ de ] T ≅ T']].
  Proof.
    intros Hconv ; split.
    + now apply conv_neu_sound.
    + intros.
      eapply conv_neu_typing.
      1: now eapply conv_neu_sym.
      eassumption.
    + intros.
      now eapply conv_neu_typing.
  Qed.

  Lemma conv_neu_trans Γ A n1 n2 n3 :
    [Γ |- n1 ~ n2 : A] ->
    [Γ |- n2 ~ n3 : A] ->
    [Γ |- n1 ~ n3 : A].
  Proof.
    intros H H'.
    induction H in n3, H' |- *.
    1-4: eapply neuConvGen in H' ; cbn in * ; refold ; prod_hyp_splitter ; subst.
    - now econstructor.
    - eapply conv_neu_typing in H.
      2: clear H ; eauto using conv_neu_sound with boundary.
      econstructor ; eauto.
      + eapply IHDeclNeutralConversion.
        econstructor ; eauto.
        now apply TypeSym.
      + eapply TermTrans ; eauto.
        econstructor ; tea.
        now eapply prod_ty_inj in H.
    - econstructor ; eauto.
      + now eapply TypeTrans.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        eapply TypeSym, typing_subst1 ; tea.
        do 2 econstructor ; boundary.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        eapply TypeSym, elimSuccHypTy_conv ; tea.
        all: boundary.
    - econstructor ; eauto.
      now eapply TypeTrans.
    - econstructor ; eauto.
      eapply IHDeclNeutralConversion.
      econstructor ; eauto.
      now eapply TypeSym.
  Qed.

End NeuConvPER.
