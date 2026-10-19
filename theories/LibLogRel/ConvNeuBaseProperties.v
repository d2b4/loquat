(** The properties of neutral conversion that the logical relation
    asks of a typing instance and that mention no term constructor, for
    the systems built from LogRel-Coq. Each system's
    GenericTypingBundle.v re-exports them, names the class for its
    terms and neutral terms, and bundles it with the properties of
    neutral conversion that mention its term constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the fields
    convneu_equiv, convneu_conv, convneu_wk and convneu_whne of the
    class ConvNeuProperties, made a class of their own. Moved here from
    the copies of GenericTypingBundle.v in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and the
    neutral-term predicate made an implicit argument.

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

Section ConvNeuBaseProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {whne : term -> Type}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class ConvNeuBaseProperties :=
  {
    convneu_equiv {Γ : list term} {A} :: PER (conv_neu_ty Γ A) ;
    convneu_conv {Γ t u A A'} : [Γ |- t ~ u : A] -> [Γ |- A ≅ A'] -> [Γ |- t ~ u : A'] ;
    convneu_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ~ u : A] -> [Δ |- t⟨ρ⟩ ~ u⟨ρ⟩ : A⟨ρ⟩] ;
    convneu_whne {Γ A t u} : [Γ |- t ~ u : A] -> whne t;
  }.

End ConvNeuBaseProperties.
