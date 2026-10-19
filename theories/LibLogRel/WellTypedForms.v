(** Well-typed weak-head normal forms at a type former, generic over
    the terms: the functions at a Π type and the pairs at a Σ type, each
    a canonical form or a neutral. Each system's GenericTyping.v
    re-exports these definitions and gives its term formers by instance.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: isWfFun and isWfPair.
    Moved here from the copies of that file in MLTT, MLTTSigmaId,
    MLTTSigmaId_WeakJ, MLTTUniverses and MLTTTarget, with the terms made
    a parameter, the term formers found by instance resolution
    (LibLogRel.TermFormers), and substitution reached by instance
    resolution.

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

Section WellTypedForms.

  Context {term : Set} {SubstT : Subst1 (nat -> term) term term}
    {VarT : Var nat term}
    `{Prod : HasProd term} `{Lam : HasLam term}
    `{Sig : HasSig term} `{Pair : HasPair term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** *** Well-typed weak-head normal forms at a type former *)

  Inductive isWfFun (Γ : list term) (A B : term) : term -> Set :=
    LamWfFun : forall A' t : term,
      [Γ |- A'] -> [Γ |- A ≅ A'] -> [Γ,, A |- t : B] (*-> [Γ,, A' |- t : B] *) -> isWfFun Γ A B (Lam A' t)
  | NeWfFun : forall f : term, [Γ |- f ~ f : Prod A B] -> isWfFun Γ A B f.

  Inductive isWfPair (Γ : list term) (A B : term) : term -> Set :=
    PairWfPair : forall A' B' a b : term,
      [Γ |- A'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- a : A] ->
      [Γ |- B[a..]] ->
      [Γ |- B'[a..]] ->
      [Γ |- B[a..] ≅ B'[a..]] ->
      [Γ |- b : B[a..]] ->
      isWfPair Γ A B (Pair A' B' a b)
  | NeWfPair : forall n : term, [Γ |- n ~ n : Sig A B] -> isWfPair Γ A B n.

End WellTypedForms.
