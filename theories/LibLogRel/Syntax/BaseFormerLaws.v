(** Renaming through the universe, the natural numbers, zero, the
    successor and the empty type, and substitution through the
    universe, the natural numbers, zero and the empty type, generic over
    the terms. Each system
    whose universe is one term instantiates the class, its fields
    holding by computation on its terms; the universe at each level is
    LibLogRel.Syntax.FormerLaws's.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming and substitution compute through these formers;
    the substitution of the successor is
    LibLogRel.Syntax.ElimSuccLaws's.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.

Open Scope asubst_scope.

(** The universe, the natural numbers, zero and the empty type are
    closed, under renaming and under substitution, and renaming goes
    under the successor. *)
Class BaseFormerLaws {term : Set} `{U : HasU term} `{Nat : HasNat term}
  `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
  `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} := {
  U_ren (ρ : nat -> nat) : @eq term (U : term)⟨ρ⟩ U ;
  Nat_ren (ρ : nat -> nat) : @eq term (Nat : term)⟨ρ⟩ Nat ;
  Zero_ren (ρ : nat -> nat) : @eq term (Zero : term)⟨ρ⟩ Zero ;
  Succ_ren n (ρ : nat -> nat) : @eq term (Succ n)⟨ρ⟩ (Succ n⟨ρ⟩) ;
  Empty_ren (ρ : nat -> nat) : @eq term (Empty : term)⟨ρ⟩ Empty ;
  U_subst (σ : nat -> term) : @eq term (U : term)[σ] U ;
  Nat_subst (σ : nat -> term) : @eq term (Nat : term)[σ] Nat ;
  Zero_subst (σ : nat -> term) : @eq term (Zero : term)[σ] Zero ;
  Empty_subst (σ : nat -> term) : @eq term (Empty : term)[σ] Empty }.
