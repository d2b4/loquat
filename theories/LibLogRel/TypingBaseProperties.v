(** The properties of type formation and typing that the logical
    relation asks of a typing instance and that mention no term
    constructor, for the systems built from LogRel-Coq; and, as the
    class WfTypeUnivProperties, those of type formation that mention
    the universe, for D1, D2 and D2-W, whose one universe it names.
    Each system's GenericTypingProperties.v re-exports them and names
    the classes for its terms and universe, and the bundle of its
    GenericTypingBundle.v pairs them with the properties of type
    formation and typing that mention its other term constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the fields wft_wk,
    wft_U and wft_term of the class WfTypeProperties, and ty_wk, ty_exp
    and ty_conv of the class TypingProperties, made classes of their
    own, wft_U and wft_term the class WfTypeUnivProperties on
    2026-11-02. Moved here from the copies of GenericTypingProperties.v
    in MLTT, MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a
    parameter and the universe made an implicit argument of
    WfTypeUnivProperties.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.JudgmentNotations, LibLogRel.AutoSubst,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.WellWeakening.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
Import UnscopedNotations.

Section TypingBaseProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {U : term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class WfTypeBaseProperties :=
  {
    wft_wk {Γ Δ A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A] -> [Δ |- A⟨ρ⟩] ;
  }.

  (** The universe is a type, and so is each of its terms: a class of
      its own, since D3 and D5 have a universe at each level and take
      a term of one as a type only under a decoding. *)
  Class WfTypeUnivProperties :=
  {
    wft_U {Γ} :
      [ |- Γ ] ->
      [ Γ |- U ] ;
    wft_term {Γ} {A} :
      [ Γ |- A : U ] ->
      [ Γ |- A ] ;
  }.

  Class TypingBaseProperties :=
  {
    ty_wk {Γ Δ t A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t : A] -> [Δ |- t⟨ρ⟩ : A⟨ρ⟩] ;
    ty_exp {Γ t A A'} : [Γ |- t : A'] -> [Γ |- A ⤳* A'] -> [Γ |- t : A] ;
    ty_conv {Γ t A A'} : [Γ |- t : A'] -> [Γ |- A' ≅ A] -> [Γ |- t : A] ;
  }.

End TypingBaseProperties.
