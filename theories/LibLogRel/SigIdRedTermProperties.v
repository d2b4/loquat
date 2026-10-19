(** The properties of typed reduction of terms that the logical relation
    asks of a typing instance and that mention term constructors, for
    the systems built from LogRel-Coq that have Σ and identity types,
    generic over the terms: β for functions, the computation of the
    eliminator of natural numbers, β for the projections, and the
    congruence of reduction under application, the eliminators of
    natural numbers and of the empty type, and the projections. The
    reductions of J, which only D2 has, stay in it. Each system's
    GenericTypingBundle.v re-exports the class, names it for its terms
    and pairs it with the base classes.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the class
    RedTermProperties less the fields of RedTermBaseProperties and the
    reductions of J. Moved here from the copies of GenericTypingBundle.v
    in MLTTSigmaId_WeakJ and, but for J's reductions, MLTTSigmaId, with
    the terms made a parameter, the term formers found by instance
    resolution (LibLogRel.TermFormers), substitution reached by instance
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

Section SigIdRedTermProperties.

  Context {term : Set}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {elimSuccHypTy : term -> term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class RedTermProperties :=
  {
    redtm_beta {Γ : list term} {A B t u} :
      [ Γ |- A ] ->
      [ Γ ,, A |- t : B ] ->
      [ Γ |- u : A ] ->
      [ Γ |- App (Lam A t) u ⤳* t[u..] : B[u..] ] ;
    redtm_natElimZero {Γ : list term} {P hz hs} :
        [Γ ,, (Nat : term) |- P ] ->
        [Γ |- hz : P[(Zero : term)..]] ->
        [Γ |- hs : elimSuccHypTy P] ->
        [Γ |- NatElim P hz hs Zero ⤳* hz : P[(Zero : term)..]] ;
    redtm_natElimSucc {Γ : list term} {P hz hs n} :
        [Γ ,, (Nat : term) |- P ] ->
        [Γ |- hz : P[(Zero : term)..]] ->
        [Γ |- hs : elimSuccHypTy P] ->
        [Γ |- n : Nat] ->
        [Γ |- NatElim P hz hs (Succ n) ⤳* App (App hs n) (NatElim P hz hs n) : P[(Succ n)..]] ;
    redtm_app {Γ : list term} {A B f f' t} :
      [ Γ |- f ⤳* f' : Prod A B ] ->
      [ Γ |- t : A ] ->
      [ Γ |- App f t ⤳* App f' t : B[t..] ];
    redtm_natelim {Γ : list term} {P hz hs n n'} :
      [ Γ,, (Nat : term) |- P ] ->
      [ Γ |- hz : P[(Zero : term)..] ] ->
      [ Γ |- hs : elimSuccHypTy P ] ->
      [ Γ |- n ⤳* n' : Nat ] ->
      [ Γ |- NatElim P hz hs n ⤳* NatElim P hz hs n' : P[n..] ];
    redtm_emptyelim {Γ : list term} {P n n'} :
      [ Γ,, (Empty : term) |- P ] ->
      [ Γ |- n ⤳* n' : Empty ] ->
      [ Γ |- EmptyElim P n ⤳* EmptyElim P n' : P[n..] ];
    redtm_fst_beta {Γ : list term} {A B a b} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- Fst (Pair A B a b) ⤳* a : A] ;
    redtm_fst {Γ : list term} {A B p p'} :
      [Γ |- p ⤳* p' : Sig A B] ->
      [Γ |- Fst p ⤳* Fst p' : A] ;
    redtm_snd_beta {Γ : list term} {A B a b} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- Snd (Pair A B a b) ⤳* b : B[(Fst (Pair A B a b))..]] ;
    redtm_snd {Γ : list term} {A B p p'} :
      [Γ |- p ⤳* p' : Sig A B] ->
      [Γ |- Snd p ⤳* Snd p' : B[(Fst p)..]] ;
  }.

End SigIdRedTermProperties.
