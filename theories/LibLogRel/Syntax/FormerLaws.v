(** Renaming and substitution through the universe at each level,
    generic over the terms; those through variables, Π types,
    abstraction and application are LibLogRel.Syntax.PiLaws, and those
    through Σ and identity types LibLogRel.Syntax.SigIdLaws. Each
    system with universe levels instantiates the class, its fields
    holding by computation on its terms.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming and substitution compute through these formers.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.

Open Scope asubst_scope.

(** The universe at each level is closed. *)
Class FormerLaws {term : Set} `{Sort : HasSort term}
  `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} := {
  Sort_ren l (ρ : nat -> nat) : (Sort l)⟨ρ⟩ = Sort l ;
  Sort_subst l (σ : nat -> term) : (Sort l)[σ] = Sort l }.
