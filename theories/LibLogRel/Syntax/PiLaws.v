(** Renaming and substitution through variables, Π types, abstraction
    and application, generic over the terms. Each system instantiates
    the class, its fields holding by computation on its terms.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming and substitution compute through these formers.
    Split from LibLogRel.Syntax.FormerLaws, whose Π, application and
    variable laws it holds, so that the systems without universe levels
    instantiate it too.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.

Open Scope asubst_scope.

(** A binder's renaming lifts the renaming, and its substitution takes
    the first variable to itself and shifts the others. *)
Class PiLaws {term : Set} `{Rel : HasRel term} `{Prod : HasProd term}
  `{Lam : HasLam term} `{App : HasApp term}
  `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} := {
  Rel_ren n (ρ : nat -> nat) : (Rel n)⟨ρ⟩ = Rel (ρ n) ;
  Prod_ren A B (ρ : nat -> nat) : (Prod A B)⟨ρ⟩ = Prod A⟨ρ⟩ B⟨up_ren ρ⟩ ;
  Lam_ren A t (ρ : nat -> nat) : (Lam A t)⟨ρ⟩ = Lam A⟨ρ⟩ t⟨up_ren ρ⟩ ;
  App_ren t u (ρ : nat -> nat) : (App t u)⟨ρ⟩ = App t⟨ρ⟩ u⟨ρ⟩ ;
  Rel_subst n (σ : nat -> term) : (Rel n)[σ] = σ n ;
  Prod_subst A B (σ : nat -> term) :
    (Prod A B)[σ] = Prod A[σ] B[Rel 0 .: σ >> ren1 ↑] ;
  Lam_subst A t (σ : nat -> term) :
    (Lam A t)[σ] = Lam A[σ] t[Rel 0 .: σ >> ren1 ↑] ;
  App_subst t u (σ : nat -> term) : (App t u)[σ] = App t[σ] u[σ] }.
