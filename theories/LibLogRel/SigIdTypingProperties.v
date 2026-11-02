(** The properties of typing that the logical relation asks of a typing
    instance and that mention term constructors, for the systems built
    from LogRel-Coq that have Σ and identity types, generic over the
    terms: the typing rules of variables and of the formers,
    introductions and eliminations of Π, natural numbers, the empty
    type, Σ and identity types. The rules that type the formers in the
    universe are a class of their own, TypingUnivProperties, so that D3
    and D5, whose universes are a hierarchy of codes, take the rest.
    Each system's GenericTypingProperties.v re-exports the classes and
    names them for its terms, and the bundle of its
    GenericTypingBundle.v pairs them with the base classes.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the class
    TypingProperties less the fields of TypingBaseProperties. Moved
    here from the copy of GenericTypingProperties.v in MLTTSigmaId,
    which MLTTSigmaId_WeakJ extends by one field, with the terms made a
    parameter, the term formers and variables found by instance
    resolution (LibLogRel.TermFormers), renaming and substitution
    reached by instance resolution, and the type of successor cases,
    elimSuccHypTy, made an implicit argument.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.WellWeakening,
    LibLogRel.Syntax.ContextAccess,
    LibLogRel.AutoSubst.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening ContextAccess.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SigIdTypingProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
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
    `{!RedType term ta} `{!RedTerm term ta}.

  Class TypingProperties :=
  {
    ty_var {Γ : list term} {n decl} :
      [   |- Γ ] ->
      in_ctx Γ n decl ->
      [ Γ |- Rel n : decl ] ;
    ty_lam {Γ : list term}  {A B t} :
        [ Γ |- A ] ->
        [ Γ ,, A |- t : B ] ->
        [ Γ |- Lam A t : Prod A B] ;
    ty_app {Γ : list term}  {f a A B} :
        [ Γ |- f : Prod A B ] ->
        [ Γ |- a : A ] ->
        [ Γ |- App f a : B[a ..] ] ;
    ty_zero {Γ : list term} :
        [|-Γ] ->
        [Γ |- Zero : Nat] ;
    ty_succ {Γ : list term} {n} :
        [Γ |- n : Nat] ->
        [Γ |- Succ n : Nat] ;
    ty_natElim {Γ : list term} {P hz hs n : term} :
      [Γ ,, (Nat : term) |- P ] ->
      [Γ |- hz : P[(Zero : term)..]] ->
      [Γ |- hs : elimSuccHypTy P] ->
      [Γ |- n : Nat] ->
      [Γ |- NatElim P hz hs n : P[n..]] ;
    ty_emptyElim {Γ : list term} {P e : term} :
      [Γ ,, (Empty : term) |- P ] ->
      [Γ |- e : Empty] ->
      [Γ |- EmptyElim P e : P[e..]] ;
    ty_pair {Γ : list term} {A B a b} :
        [ Γ |- A ] ->
        [Γ ,, A |- B ] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        [Γ |- Pair A B a b : Sig A B] ;
    ty_fst {Γ : list term} {A B p} :
        [Γ |- p : Sig A B] ->
        [Γ |- Fst p : A] ;
    ty_snd {Γ : list term} {A B p} :
        [Γ |- p : Sig A B] ->
        [Γ |- Snd p : B[(Fst p)..]] ;
    ty_refl {Γ : list term} {A x} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- Refl A x : Id A x x] ;
    ty_IdElim {Γ : list term} {A x P hr y e : term} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
      [Γ |- hr : P[Refl A x .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- e : Id A x y] ->
      [Γ |- IdElim A x P hr y e : P[e .: y..]];
  }.

  Class TypingUnivProperties :=
  {
    ty_prod {Γ : list term} {A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        [ Γ |- Prod A B : U ] ;
    ty_nat {Γ : list term} :
        [|-Γ] ->
        [Γ |- Nat : U] ;
    ty_empty {Γ : list term} :
        [|-Γ] ->
        [Γ |- Empty : U] ;
    ty_sig {Γ : list term} {A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        [ Γ |- Sig A B : U ] ;
    ty_Id {Γ : list term} {A x y} :
      [Γ |- A : U] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- Id A x y : U] ;
  }.

End SigIdTypingProperties.
