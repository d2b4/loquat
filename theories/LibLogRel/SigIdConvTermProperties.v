(** The properties of term conversion that the logical relation asks
    of a typing instance and that mention term constructors, for the
    systems built from LogRel-Coq that have Σ and identity types,
    generic over the terms: conversion of neutrals at positive types,
    congruence at the type formers and their introductions, and η for
    functions and pairs. The congruences at the type formers in the
    universe are a class of their own, ConvTermUnivProperties, so that
    D3 and D5, whose universes are a hierarchy of codes, take the rest.
    Each system's GenericTypingProperties.v re-exports the classes and
    names them for its terms, and the bundle of its
    GenericTypingBundle.v pairs them with the base classes.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the class
    ConvTermProperties less the fields of ConvTermBaseProperties. Moved
    here from the copies of GenericTypingProperties.v in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter, the term
    formers and variables found by instance resolution
    (LibLogRel.TermFormers), renaming and substitution reached by
    instance resolution, and the positive types made an implicit
    argument.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.WellTypedForms, LibLogRel.AutoSubst.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations WellTypedForms.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SigIdConvTermProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isPosType : term -> Type}
    `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class ConvTermProperties :=
  {
    convtm_convneu {Γ : list term} {n n' A} :
      isPosType A ->
      [Γ |- n ~ n' : A] -> [Γ |- n ≅ n' : A] ;
    convtm_eta {Γ : list term} {f g A B} :
      [ Γ |- A ] ->
      [ Γ,, A |- B ] ->
      [ Γ |- f : Prod A B ] ->
      isWfFun Γ A B f ->
      [ Γ |- g : Prod A B ] ->
      isWfFun Γ A B g ->
      [ Γ ,, A |- App f⟨↑⟩ (Rel 0) ≅ App g⟨↑⟩ (Rel 0) : B ] ->
      [ Γ |- f ≅ g : Prod A B ] ;
    convtm_zero {Γ : list term} :
      [|-Γ] -> [Γ |- Zero ≅ Zero : Nat] ;
    convtm_succ {Γ : list term} {n n'} :
        [Γ |- n ≅ n' : Nat] ->
        [Γ |- Succ n ≅ Succ n' : Nat] ;
    convtm_eta_sig {Γ : list term} {p p' A B} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- p : Sig A B] ->
      isWfPair Γ A B p ->
      [Γ |- p' : Sig A B] ->
      isWfPair Γ A B p' ->
      [Γ |- Fst p ≅ Fst p' : A] ->
      [Γ |- Snd p ≅ Snd p' : B[(Fst p)..]] ->
      [Γ |- p ≅ p' : Sig A B] ;
    convtm_refl {Γ : list term} {A A' x x'} :
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- Refl A x ≅ Refl A' x' : Id A x x] ;
  }.

  Class ConvTermUnivProperties :=
  {
    convtm_prod {Γ : list term} {A A' B B'} :
      [Γ |- A : U] ->
      [Γ |- A ≅ A' : U] -> [Γ,, A |- B ≅ B' : U] ->
      [Γ |- Prod A B ≅ Prod A' B' : U] ;
    convtm_sig {Γ : list term} {A A' B B'} :
      [Γ |- A : U] ->
      [Γ |- A ≅ A' : U] -> [Γ,, A |- B ≅ B' : U] ->
      [Γ |- Sig A B ≅ Sig A' B' : U] ;
    convtm_nat {Γ : list term} :
      [|-Γ] -> [Γ |- Nat ≅ Nat : U] ;
    convtm_empty {Γ : list term} :
      [|-Γ] -> [Γ |- Empty ≅ Empty : U] ;
    convtm_Id {Γ : list term} {A A' x x' y y'} :
      (* [Γ |- A] -> ?  *)
      [Γ |- A ≅ A' : U] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- Id A x y ≅ Id A' x' y' : U ] ;
  }.

End SigIdConvTermProperties.
