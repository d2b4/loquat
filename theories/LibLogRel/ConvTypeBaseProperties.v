(** The properties of type conversion that the logical relation asks
    of a typing instance and that mention no term constructor, for the
    systems built from LogRel-Coq; and, as the class
    ConvTypeUnivProperties, those that mention the universe, for D1, D2
    and D2-W, whose one universe it names. Each system's
    GenericTypingProperties.v re-exports them and names the class for
    its terms and universe, and the bundle of its GenericTypingBundle.v
    pairs it with the properties of type conversion that mention its
    other term constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the fields
    convty_term, convty_equiv, convty_wk, convty_exp and convty_uni
    of the class ConvTypeProperties, made a class of their own,
    convty_term and convty_uni the class ConvTypeUnivProperties on
    2026-11-02. Moved
    here from the copies of GenericTypingProperties.v in MLTT,
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the universe made an implicit argument.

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

Section ConvTypeBaseProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {U : term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class ConvTypeBaseProperties :=
  {
    convty_equiv {Γ : list term} :: PER (conv_type Γ) ;
    convty_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A ≅ B] -> [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩] ;
    convty_exp {Γ A A' B B'} :
      [Γ |- A ⤳* A'] -> [Γ |- B ⤳* B'] ->
      [Γ |- A' ≅ B'] -> [Γ |- A ≅ B] ;
  }.

  (** The universe is convertible with itself, and convertible terms
      of it are convertible types: a class of its own, since D3 and D5
      have a universe at each level and take a term of one as a type
      only under a decoding. *)
  Class ConvTypeUnivProperties :=
  {
    convty_term {Γ A B} : [Γ |- A ≅ B : U] -> [Γ |- A ≅ B] ;
    convty_uni {Γ} :
      [|- Γ] -> [Γ |- U ≅ U] ;
  }.

End ConvTypeBaseProperties.
