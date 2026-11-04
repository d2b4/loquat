(** Renaming and substitution through the term formers, generic over the
    terms: through variables, Π and Σ types, identity types,
    application and the universe at each level. Each system
    instantiates the class, its fields holding by computation on its
    terms; the lemmas after it move a shift past a renaming or a
    substitution under one binder.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming and substitution compute through these formers.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.

Open Scope asubst_scope.

(** A binder's renaming lifts the renaming, and its substitution takes
    the first variable to itself and shifts the others. *)
Class FormerLaws {term : Set} `{Rel : HasRel term} `{Prod : HasProd term}
  `{Sig : HasSig term} `{Id : HasId term} `{App : HasApp term}
  `{Sort : HasSort term} `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} := {
  Rel_ren n (ρ : nat -> nat) : (Rel n)⟨ρ⟩ = Rel (ρ n) ;
  Prod_ren A B (ρ : nat -> nat) : (Prod A B)⟨ρ⟩ = Prod A⟨ρ⟩ B⟨up_ren ρ⟩ ;
  Sig_ren A B (ρ : nat -> nat) : (Sig A B)⟨ρ⟩ = Sig A⟨ρ⟩ B⟨up_ren ρ⟩ ;
  Id_ren A x y (ρ : nat -> nat) : (Id A x y)⟨ρ⟩ = Id A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ ;
  App_ren t u (ρ : nat -> nat) : (App t u)⟨ρ⟩ = App t⟨ρ⟩ u⟨ρ⟩ ;
  Sort_ren l (ρ : nat -> nat) : (Sort l)⟨ρ⟩ = Sort l ;
  Rel_subst n (σ : nat -> term) : (Rel n)[σ] = σ n ;
  Prod_subst A B (σ : nat -> term) :
    (Prod A B)[σ] = Prod A[σ] B[Rel 0 .: σ >> ren1 ↑] ;
  Sig_subst A B (σ : nat -> term) :
    (Sig A B)[σ] = Sig A[σ] B[Rel 0 .: σ >> ren1 ↑] ;
  Id_subst A x y (σ : nat -> term) : (Id A x y)[σ] = Id A[σ] x[σ] y[σ] ;
  App_subst t u (σ : nat -> term) : (App t u)[σ] = App t[σ] u[σ] ;
  Sort_subst l (σ : nat -> term) : (Sort l)[σ] = Sort l }.

Section FormerLaws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

(** A shifted term renamed under a binder is the renamed term shifted. *)
Lemma shift_up_ren (t : term) (ρ : nat -> nat) : t⟨↑⟩⟨up_ren ρ⟩ = t⟨ρ⟩⟨↑⟩.
Proof. rewrite !ren_comp; now apply ren_ext. Qed.

(** A shifted term substituted under a binder is the substituted term
    shifted. *)
Lemma shift_up_subst (a : term) (t : term) (σ : nat -> term) :
  t⟨↑⟩[a .: σ >> ren1 ↑] = t[σ]⟨↑⟩.
Proof.
  rewrite (ren_as_subst ↑ t), subst_comp, (ren_as_subst ↑ t[σ]), subst_comp.
  apply subst_ext; intros n; cbv [funcomp shift]; cbn.
  rewrite subst_var; cbn; now rewrite ren_as_subst.
Qed.

End FormerLaws.
