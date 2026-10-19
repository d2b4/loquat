(** Declarative neutral conversion of D2-W is a partial equivalence, and
    it determines the types of its sides up to conversion, with the
    cases of projections, J and tIdElimComp. The file is over 250
    lines and stays whole, as one subject.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NeutralConvProperties.v at commit
    9ca549d, its section NeuConvProperties from conv_neu_sym.
    As adapted in MLTTSigmaId/TypingProperties/NeutralConvPER.v, with
    J's last argument compared by conversion; idElimComp_ty_conv and
    the cases of tIdElimComp are written here.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.SubstConsequences,
    MLTTSigmaId_WeakJ.TypingProperties.Stability,
    MLTTSigmaId_WeakJ.TypingProperties.Boundary,
    MLTTSigmaId_WeakJ.TypingProperties.ConvCtx,
    MLTTSigmaId_WeakJ.TypingProperties.TypeInjectivity,
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConv, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Stability
  Boundary ConvCtx TypeInjectivity NeutralConv.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingData.

(** ** Neutral conversion is a partial equivalence *)

Section NeuConvPER.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma idElimComp_ty_conv Γ A A' x x' P P' hr hr' :
    [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
    [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
    [Γ |- P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]] ×
    [Γ |- tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr ≅
      tId P'[tRefl A' x' .: x'..] (tIdElim A' x' P' hr' x' (tRefl A' x')) hr'].
  Proof.
    intros.
    assert [|- Γ] by boundary.
    assert [Γ |- P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]].
    1:{
      eapply typing_subst2; tea.
      cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
      now econstructor.
    }
    split; tea.
    econstructor; tea.
    econstructor; tea.
    1,2: boundary.
    now econstructor.
  Qed.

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

    - now econstructor.

    - econstructor.
      1: econstructor ; eauto.
      eapply typing_subst1.
      + econstructor.
        eapply TermSym.
        now eapply conv_neu_sound.
      + econstructor.
        eapply sig_ty_inv.
        eauto using conv_neu_sound with boundary.

    - assert [Γ |- A' ≅ A] by now eapply TypeSym.
      assert [Γ |- x' ≅ x : A'] by
        (econstructor ; tea ; now eapply TermSym).
      assert [|- Γ,, A'] by (econstructor ; now boundary).
      econstructor.
      1: econstructor ; eauto with boundary.
      + eapply TypeSym.
        eapply stability ; eauto.
        econstructor.
        1: econstructor ; eauto using ctx_refl with boundary.
        econstructor.
        * erewrite (wk1_irr (A := A)).
          now eapply typing_wk.
        * erewrite (wk1_irr (A := A)).
          now eapply typing_wk.
        * do 2 econstructor ; eauto.
          rewrite wk1_ren_on.
          now econstructor.
      + econstructor.
        1: now eapply TermSym.
        eapply typing_subst2 ; eauto with boundary.
        econstructor ; cbn in *.
        1: now econstructor.
        replace (tId _[_] _[_] _) with (tId A x x) by now bsimpl.
        do 2 econstructor ; boundary.
      + econstructor ; tea.
        now econstructor.
      + econstructor.
        1: now eapply TermSym.
        now econstructor.
      + eapply TypeSym ; refold.
        eapply typing_subst2 ; eauto with boundary.
        cbn.
        eapply convtm_meta_conv ; eauto using conv_neu_sound.
        now bsimpl.

    - assert [Γ |- A' ≅ A] by now eapply TypeSym.
      assert [Γ |- x' ≅ x : A'] by
        (econstructor ; tea ; now eapply TermSym).
      assert [|- Γ,, A'] by (econstructor ; now boundary).
      assert [Γ,, A',, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P' ≅ P].
      1:{
        eapply TypeSym.
        eapply stability ; eauto.
        econstructor.
        1: econstructor ; eauto using ctx_refl with boundary.
        econstructor.
        * erewrite (wk1_irr (A := A)).
          now eapply typing_wk.
        * erewrite (wk1_irr (A := A)).
          now eapply typing_wk.
        * do 2 econstructor ; eauto.
          rewrite wk1_ren_on.
          now econstructor.
      }
      edestruct (idElimComp_ty_conv Γ A A' x x' P P' hr hr') as [HP HId]; tea.
      econstructor.
      1: eapply neuConvIdComp; tea.
      1: econstructor; [now eapply TermSym|eassumption].
      now eapply TypeSym.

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

    - eapply termGen' in Hty as [? [(?&?&[-> []%IHHconv%sig_ty_inj])]].
      now eapply TypeTrans.

    - eapply termGen' in Hty as [? [(?&?&[-> []%IHHconv%sig_ty_inj])]].
      eapply TypeTrans ; tea.
      eapply typing_subst1.
      2: eassumption.
      econstructor ; eauto.
      now eapply conv_neu_sound.

    - eapply termGen' in Hty as [? [[->]]] ; refold.
      eapply TypeTrans ; tea.
      eapply typing_subst2 ; tea.
      1: boundary.
      cbn.
      eapply convtm_meta_conv.
      1: eassumption.
      all: now bsimpl.

    - eapply termGen' in Hty as [? [[->]]] ; refold.
      eapply TypeTrans ; tea.
      eapply idElimComp_ty_conv; tea.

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
    1-8: eapply neuConvGen in H' ; cbn in * ; refold ; prod_hyp_splitter ; subst.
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
      econstructor ; tea.
      eapply TypeSym, conv_neu_typing ; tea.
      eauto using conv_neu_sound with boundary.
    - econstructor ; eauto.
      eapply IHDeclNeutralConversion.
      econstructor ; tea.
      eapply TypeSym, conv_neu_typing ; tea.
      eauto using conv_neu_sound with boundary.
    - assert [|- Γ,, A ≅ Γ ,, A'] by
        (constructor ; eauto using ctx_refl with boundary).
      econstructor ; eauto.
      + now eapply TypeTrans.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        now eapply TypeSym.
      + eapply TypeTrans ; tea.
        eapply stability ; tea.
        econstructor ; tea.
        econstructor ; tea.
        * erewrite (wk1_irr (A := A')).
          eapply typing_wk ; boundary.
        * erewrite (wk1_irr (A := A')).
          eapply typing_wk ; boundary.
        * do 2 econstructor ; eauto.
          1: boundary.
          rewrite wk1_ren_on.
          now econstructor.
      + eapply TermTrans ; tea ; refold.
        econstructor ; tea.
        eapply typing_subst2 ; eauto ; cycle -1.
        * now apply TypeSym.
        * boundary.
        * now apply TermSym.
        * cbn.
          eapply TermSym ; refold.
          replace (tId _ _ _) with (tId A x x') by now bsimpl.
          econstructor.
          1: now econstructor.
          constructor ; tea.
          all: now constructor ; boundary.
      + eapply TermTrans ; eauto ; refold.
        econstructor ; tea.
        now apply TypeSym.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        eapply TypeSym.
        now econstructor.
    - assert [|- Γ,, A ≅ Γ ,, A'] by
        (constructor ; eauto using ctx_refl with boundary).
      edestruct (idElimComp_ty_conv Γ A A' x x' P P' hr hr') as [HP _]; tea.
      eapply neuConvIdComp.
      + now eapply TypeTrans.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        now eapply TypeSym.
      + eapply TypeTrans ; tea.
        eapply stability ; tea.
        econstructor ; tea.
        econstructor ; tea.
        * erewrite (wk1_irr (A := A')).
          eapply typing_wk ; boundary.
        * erewrite (wk1_irr (A := A')).
          eapply typing_wk ; boundary.
        * do 2 econstructor ; eauto.
          1: boundary.
          rewrite wk1_ren_on.
          now econstructor.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        now eapply TypeSym.
    - econstructor ; eauto.
      eapply IHDeclNeutralConversion.
      econstructor ; eauto.
      now eapply TypeSym.
  Qed.

End NeuConvPER.
