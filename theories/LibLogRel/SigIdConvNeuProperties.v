(** The properties of neutral conversion that the logical relation asks
    of a typing instance and that mention term constructors, for the
    systems built from LogRel-Coq that have Σ and identity types,
    generic over the terms: variables, application, the eliminators of
    natural numbers and of the empty type, and the projections. The
    neutral conversion of J differs between the systems and stays in
    each. Each system's GenericTypingBundle.v re-exports the class,
    names it for its terms and pairs it with the base classes.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the class
    ConvNeuProperties less the fields of ConvNeuBaseProperties and the
    case of J. Moved here from the copies of GenericTypingBundle.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter,
    the term formers and variables found by instance resolution
    (LibLogRel.TermFormers), substitution reached by instance
    resolution, and the type of successor cases, elimSuccHypTy, made an
    implicit argument.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.AutoSubst.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SigIdConvNeuProperties.

  Context {term : Set}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {elimSuccHypTy : term -> term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Fst : HasFst term} `{Snd : HasSnd term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class ConvNeuProperties :=
  {
    convneu_var {Γ : list term} {n A} :
      [Γ |- Rel n : A] -> [Γ |- Rel n ~ Rel n : A] ;
    convneu_app {Γ : list term} {f g t u A B} :
      [ Γ |- f ~ g : Prod A B ] ->
      [ Γ |- t ≅ u : A ] ->
      [ Γ |- App f t ~ App g u : B[t..] ] ;
    convneu_natElim {Γ : list term} {P P' hz hz' hs hs' n n' : term} :
        [Γ ,, (Nat : term) |- P ≅ P'] ->
        [Γ |- hz ≅ hz' : P[(Zero : term)..]] ->
        [Γ |- hs ≅ hs' : elimSuccHypTy P] ->
        [Γ |- n ~ n' : Nat] ->
        [Γ |- NatElim P hz hs n ~ NatElim P' hz' hs' n' : P[n..]] ;
    convneu_emptyElim {Γ : list term} {P P' e e' : term} :
        [Γ ,, (Empty : term) |- P ≅ P'] ->
        [Γ |- e ~ e' : Empty] ->
        [Γ |- EmptyElim P e ~ EmptyElim P' e' : P[e..]] ;
    convneu_fst {Γ : list term} {A B p p'} :
      [Γ |- p ~ p' : Sig A B] ->
      [Γ |- Fst p ~ Fst p' : A] ;
    convneu_snd {Γ : list term} {A B p p'} :
      [Γ |- p ~ p' : Sig A B] ->
      [Γ |- Snd p ~ Snd p' : B[(Fst p)..]] ;
  }.

End SigIdConvNeuProperties.
