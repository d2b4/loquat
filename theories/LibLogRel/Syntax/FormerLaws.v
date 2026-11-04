(** Renaming and substitution through the term formers, generic over the
    terms: through Σ types, identity types and the universe at each
    level; those through variables, Π types, abstraction and
    application are LibLogRel.Syntax.PiLaws. Each system instantiates
    the class, its fields holding by computation on its terms; the
    lemmas after it rename and substitute Σ and identity types as the
    systems state it.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming and substitution compute through these formers.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.WellWeakening, LibLogRel.Syntax.PiLaws.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening PiLaws.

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
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Sig : HasSig term} `{Id : HasId term}
  `{Sort : HasSort term}
  {FLaws : FormerLaws (Rel := Rel) (Sig := Sig) (Id := Id) (Sort := Sort)}.

(** ** Σ and identity types under a renaming or a substitution, as the
    systems state them *)

Lemma wk_sig {Γ Δ : list term} {A B} (ρ : Δ ≤ Γ) :
  Sig A⟨ρ⟩ B⟨wk_up A ρ⟩ = (Sig A B)⟨ρ⟩.
Proof. symmetry; exact (Sig_ren _ _ _). Qed.

Lemma wk_Id {Γ Δ : list term} {A x y} (ρ : Δ ≤ Γ) :
  Id A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ = (Id A x y)⟨ρ⟩.
Proof. symmetry; exact (Id_ren _ _ _ _). Qed.

Context `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  (subst_fun : (nat -> term) -> term -> term)
  (up_ren_fun : (nat -> nat) -> nat -> nat)
  (up_subst_fun : (nat -> term) -> nat -> term)
  {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}.

Lemma subst_sig (A B : term) (σ : nat -> term) :
  (Sig A B)[σ] = Sig A[σ] B[up_subst_fun σ].
Proof.
  rewrite Sig_subst; f_equal.
  apply subst_ext; intros n; rewrite (@up_subst_fun_eq _ _ _ _ _ _ _ SFLaws σ n).
  destruct n; cbn; [apply Rel_ids|reflexivity].
Qed.

End FormerLaws.
