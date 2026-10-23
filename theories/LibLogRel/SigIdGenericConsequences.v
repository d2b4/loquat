(** First consequences of the generic typing interface of the systems
    built from LogRel-Coq that have Σ and identity types, generic over
    the terms: well-typed reduction is stable under weakening and
    conversion, closed under application and the computation of the
    eliminator of natural numbers at zero, and conversion is closed
    under well-typed expansion. The lemma redtmwf_appwk, which computes
    a renaming of a Π type, stays in each system's
    GenericConsequences.v, which re-exports this file.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the lemmas redtywf_wk
    to redtmwf_natElimZero but redtmwf_appwk. Moved here from the copies
    of GenericConsequences.v in MLTTSigmaId and MLTTSigmaId_WeakJ, with
    the terms made a parameter, the term formers found by instance
    resolution (LibLogRel.TermFormers), the type of successor cases,
    elimSuccHypTy, an implicit argument, and each proof by gen_typing
    written with the fields it uses.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.GenericProperties, LibLogRel.AutoSubst,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.WellWeakening, and
    the property classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.RedTypeProperties, LibLogRel.RedTermBaseProperties,
    LibLogRel.SigIdTypingProperties and LibLogRel.SigIdRedTermProperties.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics TermFormers JudgmentNotations
  GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties RedTypeProperties
  RedTermBaseProperties SigIdTypingProperties SigIdRedTermProperties.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SigIdGenericConsequences.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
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
    `{!WfTypeBaseProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}.

  (** *** Properties of well-typed reduction *)

  Lemma redtywf_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A :⤳*: B] -> [Δ |- A⟨ρ⟩ :⤳*: B⟨ρ⟩].
  Proof.
    intros ? []; constructor; [now eapply wft_wk | now eapply redty_wk].
  Qed.

  Lemma redtywf_term {Γ A B} :
      [ Γ |- A :⤳*: B : (U : term)] -> [Γ |- A :⤳*: B ].
  Proof.
    intros []; constructor; [now eapply wft_term | now eapply redty_term].
  Qed.

  (** Almost all of the RedTermProperties can be derived
    for the well-formed reduction [Γ |- t :⤳*: u : A]
    but for application (which requires stability of typing under substitution). *)

  Definition redtmwf_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t :⤳*: u : A] -> [Δ |- t⟨ρ⟩ :⤳*: u⟨ρ⟩ : A⟨ρ⟩].
  Proof.
    intros ? []; constructor; [now eapply ty_wk | now eapply redtm_wk].
  Qed.

  Definition redtmwf_conv {Γ} {t u A B} :
      [Γ |- t :⤳*: u : A] ->
      [Γ |- A ≅ B ] ->
      [Γ |- t :⤳*: u : B].
  Proof.
    intros [wfl red'] ?.
    constructor; [now eapply ty_conv | now eapply redtm_conv].
  Qed.

  Definition convty_wfexp {Γ A A' B B'} :
    [Γ |- A :⤳*: A'] ->
    [Γ |- B :⤳*: B'] ->
    [Γ |- A' ≅ B'] ->
    [Γ |- A ≅ B].
  Proof.
    intros [] []; now eapply convty_exp.
  Qed.

  Definition convtm_wfexp {Γ A A' t t' u u'} :
    [Γ |- A :⤳*: A'] ->
    [Γ |- t :⤳*: t' : A'] ->
    [Γ |- u :⤳*: u' : A'] ->
    [Γ |- t' ≅ u' : A'] ->
    [Γ |- A' ≅ A'] ->
    [Γ |- t ≅ u : A].
  Proof.
    intros redA [] [] ? ?.
    assert [Γ |- A' ≅ A] by
      (eapply convty_wfexp; tea; now eapply redtywf_refl, tyr_wf_r).
    eapply convtm_conv; tea.
    eapply convtm_exp; tea; now eapply tyr_wf_r.
  Qed.

  Lemma redtmwf_app {Γ A B f f' t} :
    [ Γ |- f :⤳*: f' : Prod A B ] ->
    [ Γ |- t : A ] ->
    [ Γ |- App f t :⤳*: App f' t : B[t..] ].
  Proof.
    intros [] ?; constructor; [now eapply ty_app | now eapply redtm_app].
  Qed.

  Lemma redtmwf_natElimZero {Γ P hz hs} :
    [Γ ,, (Nat : term) |- P ] ->
    [Γ |- hz : P[(Zero : term)..]] ->
    [Γ |- hs : elimSuccHypTy P] ->
    [Γ |- NatElim P hz hs Zero :⤳*: hz : P[(Zero : term)..]].
  Proof.
    intros ???; constructor; tea; now eapply redtm_natElimZero.
  Qed.

End SigIdGenericConsequences.
