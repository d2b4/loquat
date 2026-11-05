(** The type of the successor case of the recursor on the natural
    numbers, generic over the terms: a class stating it as the Π type
    it unfolds to, and the substitution of the successor.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024): the definition
    elimSuccHypTy of theories/AutoSubst/Extra.v at commit 9ca549d,
    stated here as the class's law, for the move of the copies of
    LogicalRelation/Introductions/Nat.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ; each of those systems instantiates the class by
    computation on its definition of elimSuccHypTy.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
Import UnscopedNotations.

Open Scope asubst_scope.

(** The type of the successor case is the Π type over the natural
    numbers of the arrow from the motive to the motive at the
    successor of the variable, and substitution goes under the
    successor. *)
Class ElimSuccHypLaws {term : Set} `{Rel : HasRel term} `{Prod : HasProd term}
  `{Nat : HasNat term} `{Succ : HasSucc term}
  `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} `{VarT : Var nat term}
  (elimSuccHypTy : term -> term) := {
  elimSuccHypTy_eq P : elimSuccHypTy P =
    Prod Nat (Prod P (P[Succ (Rel 0) .: ↑ >> ids])⟨↑⟩) ;
  Succ_subst n (σ : nat -> term) : (Succ n)[σ] = Succ n[σ] }.
