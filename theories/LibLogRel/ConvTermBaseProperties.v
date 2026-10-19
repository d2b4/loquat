(** The properties of term conversion that the logical relation asks
    of a typing instance and that mention no term constructor, for the
    systems built from LogRel-Coq. Each system's
    GenericTypingProperties.v re-exports them and names the class for
    its terms, and the bundle of its GenericTypingBundle.v pairs it with
    the properties of term conversion that mention its term
    constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the fields
    convtm_equiv, convtm_conv, convtm_wk and convtm_exp of the class
    ConvTermProperties, made a class of their own. Moved here from the
    copies of GenericTypingProperties.v in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.JudgmentNotations, LibLogRel.AutoSubst,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.WellWeakening,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
Import UnscopedNotations.

Section ConvTermBaseProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class ConvTermBaseProperties :=
  {
    convtm_equiv {Γ : list term} {A} :: PER (conv_term Γ A) ;
    convtm_conv {Γ t u A A'} : [Γ |- t ≅ u : A] -> [Γ |- A ≅ A'] -> [Γ |- t ≅ u : A'] ;
    convtm_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ≅ u : A] -> [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩] ;
    convtm_exp {Γ A t t' u u'} :
      [Γ |- t ⤳* t' : A] -> [Γ |- u ⤳* u' : A] ->
      [Γ |- A] -> [Γ |- t' : A] -> [Γ |- u' : A] ->
      [Γ |- A ≅ A] -> [Γ |- t' ≅ u' : A] -> [Γ |- t ≅ u : A] ;
  }.

End ConvTermBaseProperties.
