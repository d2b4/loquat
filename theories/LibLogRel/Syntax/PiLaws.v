(** Renaming and substitution through variables, Π types, abstraction
    and application, generic over the terms. Each system instantiates
    the class, its fields holding by computation on its terms; the
    lemmas after it name the variables, move a shift past a
    substitution under a binder, and rename and substitute Π types,
    abstractions and arrows as the systems state it.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming and substitution compute through these formers.
    Split from LibLogRel.Syntax.FormerLaws, whose Π, application and
    variable laws it holds, so that the systems without universe levels
    instantiate it too.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.WellWeakening, LibLogRel.Syntax.WellWeakeningLemmas.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening WellWeakeningLemmas.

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

Section PiLaws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}.

(** The variables of the formers are the substitutions' variables. *)
Lemma Rel_ids n : Rel n = ids n.
Proof.
  transitivity (Rel n)[ids]; [symmetry; apply subst_ids|].
  apply Rel_subst.
Qed.

(** A term renamed under a binder by the shift, then substituted at
    the first variable by the first variable, is the term. *)
Lemma up_shift_var (t : term) : t⟨up_ren ↑⟩[(Rel 0)..] = t.
Proof.
  rewrite ren_as_subst, subst_comp, <- subst_ids.
  apply subst_ext; intros [|n]; cbn; rewrite subst_var; cbn.
  - apply Rel_ids.
  - reflexivity.
Qed.

(** A shifted term substituted under a binder is the substituted term
    shifted. *)
Lemma shift_up_subst (a : term) (t : term) (σ : nat -> term) :
  t⟨↑⟩[a .: σ >> ren1 ↑] = t[σ]⟨↑⟩.
Proof.
  rewrite (ren_as_subst ↑ t), subst_comp, (ren_as_subst ↑ t[σ]), subst_comp.
  apply subst_ext; intros n; cbv [funcomp shift]; cbn.
  rewrite subst_var; cbn; now rewrite ren_as_subst.
Qed.

(** ** Π types, abstractions and arrows under a renaming or a
    substitution, as the systems state them *)

Lemma wk_prod {Γ Δ : list term} {A B} (ρ : Δ ≤ Γ) :
  Prod A⟨ρ⟩ B⟨wk_up A ρ⟩ = (Prod A B)⟨ρ⟩.
Proof. symmetry; exact (Prod_ren _ _ _). Qed.

Lemma wk_lam {Γ Δ : list term} {A t} (ρ : Δ ≤ Γ) :
  Lam A⟨ρ⟩ t⟨wk_up A ρ⟩ = (Lam A t)⟨ρ⟩.
Proof. symmetry; exact (Lam_ren _ _ _). Qed.

(** The arrow [A → B] is [Prod A B⟨↑⟩]. *)
Lemma arr_ren (A B : term) (ρ : nat -> nat) :
  (Prod A B⟨↑⟩)⟨ρ⟩ = Prod A⟨ρ⟩ B⟨ρ⟩⟨↑⟩.
Proof. now rewrite Prod_ren, shift_up_ren. Qed.

Lemma subst_arr (A B : term) (σ : nat -> term) :
  (Prod A B⟨↑⟩)[σ] = Prod A[σ] B[σ]⟨↑⟩.
Proof. now rewrite Prod_subst, shift_up_subst. Qed.

Context (subst_fun : (nat -> term) -> term -> term)
  (up_ren_fun : (nat -> nat) -> nat -> nat)
  (up_subst_fun : (nat -> term) -> nat -> term)
  {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}.

(** A substitution under a binder, at the systems' lifting of
    substitutions. *)
Lemma up_subst_fun_subst (σ : nat -> term) (t : term) :
  t[Rel 0 .: σ >> ren1 ↑] = t[up_subst_fun σ].
Proof.
  apply subst_ext; intros n; rewrite (@up_subst_fun_eq _ _ _ _ _ _ _ FLaws σ n).
  destruct n; cbn; [apply Rel_ids|reflexivity].
Qed.

Lemma subst_prod (A B : term) (σ : nat -> term) :
  (Prod A B)[σ] = Prod A[σ] B[up_subst_fun σ].
Proof. now rewrite Prod_subst, up_subst_fun_subst. Qed.

Lemma subst_lam (A t : term) (σ : nat -> term) :
  (Lam A t)[σ] = Lam A[σ] t[up_subst_fun σ].
Proof. now rewrite Lam_subst, up_subst_fun_subst. Qed.

End PiLaws.
