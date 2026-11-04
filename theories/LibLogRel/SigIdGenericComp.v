(** Derived rules of the generic typing interface of the systems built
    from LogRel-Coq that have Σ and identity types, generic over the
    terms, that compute a renaming or a substitution through a term
    former: β for the identity function and for a composition, the
    conversion of identity functions and of compositions, and the
    typing of a composition. η, abstraction and application under a
    weakening are LibLogRel.SigIdGenericEta.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the lemmas
    redtm_id_beta, convtm_id, ty_comp, redtm_comp_beta, convtm_comp_app
    and convtm_comp. Moved here from the copies of GenericDerived.v and
    GenericDerivedComp.v in MLTTSigmaId, MLTTSigmaId_WeakJ,
    MLTTUniverses and MLTTTarget, with the terms made a parameter, the
    term formers found by instance resolution (LibLogRel.TermFormers),
    the simple arrow Prod A B⟨↑⟩, the identity function Lam A (Rel 0)
    and the composition Lam A (App g⟨↑⟩ (App f⟨↑⟩ (Rel 0))) written
    out, and the proofs by gen_typing, renToWk, asimpl and bsimpl
    written with the lemmas they use and the laws of
    LibLogRel.Syntax.PiLaws.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics,
    LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.GenericProperties, LibLogRel.AutoSubst, LibLogRel.Syntax,
    the property classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.ConvNeuBaseProperties, LibLogRel.RedTermBaseProperties,
    LibLogRel.SigIdTypeProperties, LibLogRel.SigIdTypingProperties,
    LibLogRel.SigIdConvTermProperties, LibLogRel.SigIdConvNeuProperties
    and LibLogRel.SigIdRedTermProperties, and
    LibLogRel.SigIdGenericDerived.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils Tactics TermFormers
  JudgmentNotations GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTermBaseProperties SigIdTypeProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdGenericDerived.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess RawWeakening WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas
  PiLaws FormerLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SigIdGenericComp.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Laws : RenamingLaws term} {SLaws : SubstitutionLaws term}
    {elimSuccHypTy : term -> term} {isPosType whne : term -> Type}
    {red : term -> term -> Set}
    `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType)
      (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}.

  (** The laws take the section's instance, which rewriting would not
      find by itself. *)
  Let Rel_ren := @Rel_ren _ _ _ _ _ _ _ PLaws.
  Let Rel_subst := @Rel_subst _ _ _ _ _ _ _ PLaws.
  Let App_ren := @App_ren _ _ _ _ _ _ _ PLaws.
  Let App_subst := @App_subst _ _ _ _ _ _ _ PLaws.
  Let Prod_ren := @Prod_ren _ _ _ _ _ _ _ PLaws.
  Let Lam_ren := @Lam_ren _ _ _ _ _ _ _ PLaws.
  Let Lam_subst := @Lam_subst _ _ _ _ _ _ _ PLaws.

  (** Pushes a renaming or a substitution through the formers. *)
  Local Ltac push := rewrite ?Lam_ren, ?Lam_subst, ?Prod_ren, ?App_ren,
    ?App_subst, ?Rel_ren, ?Rel_subst; cbn.

  Lemma ty_wk_arr {Γ A X Y h} :
    [Γ |- A] -> [Γ |- h : Prod X Y⟨↑⟩] ->
    [Γ ,, A |- h⟨↑⟩ : Prod X⟨↑⟩ Y⟨↑⟩⟨↑⟩].
  Proof.
    intros. rewrite <- shift_up_ren, <- Prod_ren.
    now apply ty_wk1.
  Qed.

  Lemma convty_wk1 {Γ A B B'} :
    [Γ |- A] -> [Γ |- B ≅ B'] -> [Γ ,, A |- B⟨↑⟩ ≅ B'⟨↑⟩].
  Proof.
    intros.
    rewrite <- !(wk1_ren_on Γ A).
    eapply convty_wk; tea.
    now eapply wfc_cons; [eapply wfc_wft|].
  Qed.

  (** *** Derived typing, reduction and conversion judgements *)

  Lemma redtm_id_beta {Γ a A} :
    [Γ |- A] ->
    [Γ |- A ≅ A] ->
    [Γ |- a : A] ->
    [Γ |- App (Lam A (Rel 0)) a ⤳* a : A].
  Proof.
    intros.
    eapply redtm_meta_conv.
    1: eapply redtm_beta; tea.
    + now eapply ty_var0.
    + now rewrite shift_subst1.
    + now rewrite Rel_subst.
  Qed.

  Lemma convtm_id {Γ A A' B C} :
    [|- Γ] ->
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- A ≅ A'] ->
    [Γ |- A ≅ B] ->
    [Γ |- A ≅ C] ->
    [Γ ,, A |- Rel 0 ≅ Rel 0 : A⟨↑⟩] ->
    [Γ |- Lam A (Rel 0) ≅ Lam A' (Rel 0) : Prod B C⟨↑⟩].
  Proof.
    intros.
    assert [Γ |- A ≅ A] by (etransitivity; tea; now symmetry).
    eapply convtm_conv.
    2: eapply convty_simple_arr; cycle 1; tea.
    eapply convtm_eta; tea.
    { now eapply wft_wk1. }
    2:{ constructor; first [now eapply lrefl|now apply ty_var0|tea]. }
    3:{ constructor; first [now eapply lrefl|now apply ty_var0|tea]. }
    1,2: eapply ty_id; tea; now symmetry.
    assert [Γ ,, A |- A⟨↑⟩] by now eapply wft_wk1.
    eapply convtm_exp.
    - push. eapply redtm_id_beta.
      3: now eapply ty_var0.
      1: now eapply wft_wk1.
      now eapply convty_wk1.
    - push.
      assert [Γ ,, A |- A'⟨↑⟩ ≅ A⟨↑⟩]
        by (eapply convty_wk1; tea; now symmetry).
      eapply redtm_conv; tea.
      eapply redtm_id_beta.
      1: now eapply wft_wk1.
      1: now eapply lrefl.
      eapply ty_conv. 2: now symmetry.
      now eapply ty_var0.
    - assumption.
    - now eapply ty_var0.
    - now eapply ty_var0.
    - now eapply convty_wk1.
    - eassumption.
  Qed.

  Lemma ty_comp {Γ A B C f g} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- C] ->
    [Γ |- g : Prod A B⟨↑⟩] ->
    [Γ |- f : Prod B C⟨↑⟩] ->
    [Γ |- Lam A (App f⟨↑⟩ (App g⟨↑⟩ (Rel 0))) : Prod A C⟨↑⟩].
  Proof.
    intros.
    eapply ty_lam; tea.
    eapply (ty_simple_app (A := B⟨↑⟩)).
    1,2: now eapply wft_wk1.
    1: now eapply ty_wk_arr.
    eapply (ty_simple_app (A := A⟨↑⟩)).
    1,2: now eapply wft_wk1.
    1: now eapply ty_wk_arr.
    now eapply ty_var0.
  Qed.

  Lemma redtm_comp_beta {Γ A B C f g a} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- C] ->
    [Γ |- f : Prod A B⟨↑⟩] ->
    [Γ |- g : Prod B C⟨↑⟩] ->
    [Γ |- a : A] ->
    [Γ |- App (Lam A (App g⟨↑⟩ (App f⟨↑⟩ (Rel 0)))) a ⤳* App g (App f a) : C].
  Proof.
    intros.
    eapply redtm_meta_conv.
    1: eapply redtm_beta; tea.
    + eapply (ty_simple_app (A := B⟨↑⟩)).
      1,2: now eapply wft_wk1.
      1: now eapply ty_wk_arr.
      eapply (ty_simple_app (A := A⟨↑⟩)).
      1,2: now eapply wft_wk1.
      1: now eapply ty_wk_arr.
      now eapply ty_var0.
    + now rewrite shift_subst1.
    + now rewrite !App_subst, !shift_subst1, Rel_subst.
  Qed.

  Lemma convtm_comp_app {Γ A B C f f' g g'} :
    [|- Γ] ->
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- C] ->
    [Γ |- C ≅ C] ->
    [Γ |- f : Prod A B⟨↑⟩] ->
    [Γ |- f' : Prod A B⟨↑⟩] ->
    [Γ |- g : Prod B C⟨↑⟩] ->
    [Γ |- g' : Prod B C⟨↑⟩] ->
    [Γ ,, A |- App g⟨↑⟩ (App f⟨↑⟩ (Rel 0)) ≅ App g'⟨↑⟩ (App f'⟨↑⟩ (Rel 0)) : C⟨↑⟩] ->
    [Γ ,, A |- App (Lam A (App g⟨↑⟩ (App f⟨↑⟩ (Rel 0))))⟨↑⟩ (Rel 0)
      ≅ App (Lam A (App g'⟨↑⟩ (App f'⟨↑⟩ (Rel 0))))⟨↑⟩ (Rel 0) : C⟨↑⟩].
  Proof.
    intros.
    assert (Happ : forall h h', [Γ |- h : Prod A B⟨↑⟩] -> [Γ |- h' : Prod B C⟨↑⟩] ->
      [Γ ,, A |- App h'⟨↑⟩ (App h⟨↑⟩ (Rel 0)) : C⟨↑⟩]).
    { intros h h' Hh Hh'.
      eapply (ty_simple_app (A := B⟨↑⟩)).
      1,2: now eapply wft_wk1.
      1: now eapply ty_wk_arr.
      eapply (ty_simple_app (A := A⟨↑⟩)).
      1,2: now eapply wft_wk1.
      1: now eapply ty_wk_arr.
      now eapply ty_var0. }
    eapply convtm_exp.
    - push. rewrite !shift_up_ren.
      eapply redtm_comp_beta.
      4,5: now eapply ty_wk_arr.
      1-3: now eapply wft_wk1.
      now eapply ty_var0.
    - push. rewrite !shift_up_ren.
      eapply redtm_comp_beta.
      4,5: now eapply ty_wk_arr.
      1-3: now eapply wft_wk1.
      now eapply ty_var0.
    - now eapply wft_wk1.
    - now apply Happ.
    - now apply Happ.
    - now eapply convty_wk1.
    - assumption.
  Qed.

  Lemma convtm_comp {Γ A B C f f' g g'} :
    [|- Γ] ->
    [Γ |- A] ->
    [Γ |- A ≅ A] ->
    [Γ |- B] ->
    [Γ |- C] ->
    [Γ |- C ≅ C] ->
    [Γ |- f : Prod A B⟨↑⟩] ->
    [Γ |- f' : Prod A B⟨↑⟩] ->
    [Γ |- g : Prod B C⟨↑⟩] ->
    [Γ |- g' : Prod B C⟨↑⟩] ->
    [Γ ,, A |- App g⟨↑⟩ (App f⟨↑⟩ (Rel 0)) ≅ App g'⟨↑⟩ (App f'⟨↑⟩ (Rel 0)) : C⟨↑⟩] ->
    [Γ |- Lam A (App g⟨↑⟩ (App f⟨↑⟩ (Rel 0)))
      ≅ Lam A (App g'⟨↑⟩ (App f'⟨↑⟩ (Rel 0))) : Prod A C⟨↑⟩].
  Proof.
    intros.
    assert (Happ : forall h h', [Γ |- h : Prod A B⟨↑⟩] -> [Γ |- h' : Prod B C⟨↑⟩] ->
      [Γ ,, A |- App h'⟨↑⟩ (App h⟨↑⟩ (Rel 0)) : C⟨↑⟩]).
    { intros h h' Hh Hh'.
      eapply (ty_simple_app (A := B⟨↑⟩)).
      1,2: now eapply wft_wk1.
      1: now eapply ty_wk_arr.
      eapply (ty_simple_app (A := A⟨↑⟩)).
      1,2: now eapply wft_wk1.
      1: now eapply ty_wk_arr.
      now eapply ty_var0. }
    eapply convtm_eta; tea.
    { now eapply wft_wk1. }
    2:{ constructor; tea. now apply Happ. }
    3:{ constructor; tea. now apply Happ. }
    1,2: eapply ty_comp.
    4,5,9,10: tea.
    all: tea.
    eapply convtm_comp_app; cycle 4; tea.
  Qed.

End SigIdGenericComp.
