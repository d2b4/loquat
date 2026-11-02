(** Derived rules of the generic typing interface of the systems built
    from LogRel-Coq that have Σ and identity types, generic over the
    terms: the typing of the last two variables, the formation,
    conversion and application of simple arrows, the typing of the
    identity function, and weakening of a type and of a term by one
    type. The derived rules that compute
    a renaming or a substitution through a term former (redtm_id_beta,
    convtm_id, ty_comp and redtm_comp_beta) stay in each system's
    GenericDerived.v, which re-exports this file.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the lemmas ty_var0,
    wft_simple_arr, convty_simple_arr, ty_simple_app,
    convneu_simple_app, ty_id, ty_id' and wft_wk1. Moved here from the
    copies of GenericDerived.v in MLTTSigmaId and MLTTSigmaId_WeakJ,
    with the terms made a parameter, the term formers found by instance
    resolution (LibLogRel.TermFormers), the simple arrow Prod A B⟨↑⟩ and
    the identity function Lam A (Rel 0) written out, and the proofs by
    gen_typing, renToWk and asimpl written with the lemmas they use.
    The lemmas ty_var1 and ty_wk1 are written here, after ty_var0 and
    wft_wk1, and were moved here from D4's and D5's AxiomsTyping.v
    (MLTTUnivalence, MLTTTarget).

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericProperties,
    LibLogRel.AutoSubst, LibLogRel.Syntax, and the property classes of
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.SigIdTypeProperties, LibLogRel.SigIdTypingProperties and
    LibLogRel.SigIdConvNeuProperties.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics TermFormers JudgmentNotations
  GenericProperties TypingBaseProperties ConvTypeBaseProperties
  SigIdTypeProperties SigIdTypingProperties SigIdConvNeuProperties.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess WellWeakening WellWeakeningLemmas WeakeningSubstLemmas.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SigIdGenericDerived.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Laws : RenamingLaws term} {SLaws : SubstitutionLaws term}
    {elimSuccHypTy : term -> term}
    `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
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
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}.

  (** *** Derived typing, reduction and conversion judgements *)

  Lemma ty_var0 {Γ A} :
    [Γ |- A] ->
    [Γ ,, A |- (Rel 0 : term) : A⟨↑⟩].
  Proof.
    intros; refine (ty_var _ (in_here _ _)).
    now eapply wfc_cons; [eapply wfc_wft|].
  Qed.

  Lemma ty_var1 {Γ A B} : [Γ |- A] -> [Γ ,, A |- B] ->
    [Γ ,, A ,, B |- (Rel 1 : term) : A⟨↑⟩⟨↑⟩].
  Proof.
    intros HA HB; refine (ty_var _ (in_there _ _ _ _ (in_here _ _))).
    apply wfc_cons; [eapply wfc_wft; exact HB | exact HB].
  Qed.

  Lemma wft_wk1 {Γ A B} : [Γ |- A] -> [Γ |- B] -> [Γ ,, A |- B⟨↑⟩].
  Proof.
    intros.
    rewrite <- (wk1_ren_on Γ A).
    eapply wft_wk; tea.
    now eapply wfc_cons; [eapply wfc_wft|].
  Qed.

  Lemma ty_wk1 {Γ A t B} : [Γ |- A] -> [Γ |- t : B] -> [Γ ,, A |- t⟨↑⟩ : B⟨↑⟩].
  Proof.
    intros.
    rewrite <- (wk1_ren_on Γ A), <- (wk1_ren_on Γ A).
    eapply ty_wk; tea.
    now eapply wfc_cons; [eapply wfc_wft|].
  Qed.

  Lemma wft_simple_arr {Γ A B} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- Prod A B⟨↑⟩].
  Proof.
    intros. eapply wft_prod; tea.
    now eapply wft_wk1.
  Qed.

  Lemma convty_simple_arr {Γ A A' B B'} :
    [Γ |- A] ->
    [Γ |- A ≅ A'] ->
    [Γ |- B ≅ B'] ->
    [Γ |- Prod A B⟨↑⟩ ≅ Prod A' B'⟨↑⟩].
  Proof.
    intros; eapply convty_prod; tea.
    rewrite <- !(wk1_ren_on Γ A).
    eapply convty_wk; tea.
    now eapply wfc_cons; [eapply wfc_wft|].
  Qed.

  Lemma ty_simple_app {Γ A B f a} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- f : Prod A B⟨↑⟩] ->
    [Γ |- a : A] ->
    [Γ |- App f a : B].
  Proof.
    intros. replace B with B⟨↑⟩[a..] by now apply shift_subst1.
    eapply ty_app; tea.
  Qed.

  Lemma convneu_simple_app {Γ f g t u A B} :
      [ Γ |- f ~ g : Prod A B⟨↑⟩ ] ->
      [ Γ |- t ≅ u : A ] ->
      [ Γ |- App f t ~ App g u : B ].
  Proof.
    intros.
    replace B with B⟨↑⟩[t..] by now apply shift_subst1.
    now eapply convneu_app.
  Qed.

  Lemma ty_id {Γ A B C} :
    [Γ |- A] ->
    [Γ |- A ≅ B] ->
    [Γ |- A ≅ C] ->
    [Γ |- Lam A (Rel 0) : Prod B C⟨↑⟩].
  Proof.
    intros.
    eapply ty_conv.
    2: eapply convty_simple_arr; cycle 1; tea.
    eapply ty_lam; tea.
    now eapply ty_var0.
  Qed.

  Lemma ty_id' {Γ A} :
    [Γ |- A] ->
    [Γ |- Lam A (Rel 0) : Prod A A⟨↑⟩].
  Proof.
    intros.
    eapply ty_lam; tea.
    now eapply ty_var0.
  Qed.

End SigIdGenericDerived.
