(** Renaming and substitution through the term formers, generic over the
    terms: through Σ types, identity types and the universe at each
    level; those through variables, Π types, abstraction and
    application are LibLogRel.Syntax.PiLaws. Each system instantiates
    the class, its fields holding by computation on its terms; the
    lemmas after it move a shift past a renaming or a substitution
    under one binder.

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
Class FormerLaws {term : Set} `{Rel : HasRel term}
  `{Sig : HasSig term} `{Id : HasId term}
  `{Sort : HasSort term} `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} := {
  Sig_ren A B (ρ : nat -> nat) : (Sig A B)⟨ρ⟩ = Sig A⟨ρ⟩ B⟨up_ren ρ⟩ ;
  Id_ren A x y (ρ : nat -> nat) : (Id A x y)⟨ρ⟩ = Id A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ ;
  Sort_ren l (ρ : nat -> nat) : (Sort l)⟨ρ⟩ = Sort l ;
  Sig_subst A B (σ : nat -> term) :
    (Sig A B)[σ] = Sig A[σ] B[Rel 0 .: σ >> ren1 ↑] ;
  Id_subst A x y (σ : nat -> term) : (Id A x y)[σ] = Id A[σ] x[σ] y[σ] ;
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
