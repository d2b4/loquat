(** Renaming and substitution through Σ types and identity types,
    generic over the terms: renaming through Σ types, pairs, the
    projections, identity types, reflexivity and J, and substitution
    through Σ types, pairs, the projections, identity types and
    reflexivity. Each system with Σ and identity types instantiates the
    class, its fields holding by computation on its terms; the lemmas
    after it rename and substitute these formers as the systems state
    it.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming and substitution compute through these formers.
    Split from LibLogRel.Syntax.FormerLaws, whose laws through Σ and
    identity types it holds, so that the systems without universe
    levels instantiate it too.

    System: LibLogRel. Layer: syntax.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening PiLaws.

Open Scope asubst_scope.

(** A binder's renaming lifts the renaming, and its substitution takes
    the first variable to itself and shifts the others; J's motive is
    under two binders. *)
Class SigIdLaws {term : Set} `{Rel : HasRel term}
  `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
  `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
  `{IdElim : HasIdElim term}
  `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} := {
  Sig_ren A B (ρ : nat -> nat) : (Sig A B)⟨ρ⟩ = Sig A⟨ρ⟩ B⟨up_ren ρ⟩ ;
  Pair_ren A B a b (ρ : nat -> nat) :
    (Pair A B a b)⟨ρ⟩ = Pair A⟨ρ⟩ B⟨up_ren ρ⟩ a⟨ρ⟩ b⟨ρ⟩ ;
  Fst_ren p (ρ : nat -> nat) : (Fst p)⟨ρ⟩ = Fst p⟨ρ⟩ ;
  Snd_ren p (ρ : nat -> nat) : (Snd p)⟨ρ⟩ = Snd p⟨ρ⟩ ;
  Id_ren A x y (ρ : nat -> nat) : (Id A x y)⟨ρ⟩ = Id A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ ;
  Refl_ren A x (ρ : nat -> nat) : (Refl A x)⟨ρ⟩ = Refl A⟨ρ⟩ x⟨ρ⟩ ;
  IdElim_ren A x P hr y e (ρ : nat -> nat) :
    (IdElim A x P hr y e)⟨ρ⟩ =
    IdElim A⟨ρ⟩ x⟨ρ⟩ P⟨up_ren (up_ren ρ)⟩ hr⟨ρ⟩ y⟨ρ⟩ e⟨ρ⟩ ;
  Sig_subst A B (σ : nat -> term) :
    (Sig A B)[σ] = Sig A[σ] B[Rel 0 .: σ >> ren1 ↑] ;
  Pair_subst A B a b (σ : nat -> term) :
    (Pair A B a b)[σ] = Pair A[σ] B[Rel 0 .: σ >> ren1 ↑] a[σ] b[σ] ;
  Fst_subst p (σ : nat -> term) : (Fst p)[σ] = Fst p[σ] ;
  Snd_subst p (σ : nat -> term) : (Snd p)[σ] = Snd p[σ] ;
  Id_subst A x y (σ : nat -> term) : (Id A x y)[σ] = Id A[σ] x[σ] y[σ] ;
  Refl_subst A x (σ : nat -> term) : (Refl A x)[σ] = Refl A[σ] x[σ] }.

Section SigIdLaws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Sig : HasSig term} `{Pair : HasPair term}
  `{Fst : HasFst term} `{Snd : HasSnd term} `{Id : HasId term}
  `{Refl : HasRefl term} `{IdElim : HasIdElim term}
  {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
    (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}.

(** ** The formers under a well-formed weakening, as the systems state
    them *)

Lemma wk_sig {A B : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  Sig A⟨ρ⟩ B⟨wk_up A ρ⟩ = (Sig A B)⟨ρ⟩.
Proof. symmetry; exact (Sig_ren _ _ _). Qed.

Lemma wk_pair {A B a b : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  Pair A⟨ρ⟩ B⟨wk_up A ρ⟩ a⟨ρ⟩ b⟨ρ⟩ = (Pair A B a b)⟨ρ⟩.
Proof. symmetry; exact (Pair_ren _ _ _ _ _). Qed.

Lemma wk_fst {p : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  Fst p⟨ρ⟩ = (Fst p)⟨ρ⟩.
Proof. symmetry; exact (Fst_ren _ _). Qed.

Lemma wk_snd {p : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  Snd p⟨ρ⟩ = (Snd p)⟨ρ⟩.
Proof. symmetry; exact (Snd_ren _ _). Qed.

Lemma wk_Id {A x y : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  Id A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ = (Id A x y)⟨ρ⟩.
Proof. symmetry; exact (Id_ren _ _ _ _). Qed.

Lemma wk_refl {A x : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  Refl A⟨ρ⟩ x⟨ρ⟩ = (Refl A x)⟨ρ⟩.
Proof. symmetry; exact (Refl_ren _ _ _). Qed.

Lemma wk_idElim {A x P hr y e : term} {Δ Γ : list term} (ρ : Δ ≤ Γ) :
  IdElim A⟨ρ⟩ x⟨ρ⟩
    P⟨wk_up (Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)) (wk_up A ρ)⟩
    hr⟨ρ⟩ y⟨ρ⟩ e⟨ρ⟩ = (IdElim A x P hr y e)⟨ρ⟩.
Proof. symmetry; exact (IdElim_ren _ _ _ _ _ _ _). Qed.

(** ** Σ types and pairs substituted, at the systems' lifting of substitutions *)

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
  exact (up_subst_fun_subst subst_fun up_ren_fun up_subst_fun σ B).
Qed.

Lemma subst_pair (A B a b : term) (σ : nat -> term) :
  (Pair A B a b)[σ] = Pair A[σ] B[up_subst_fun σ] a[σ] b[σ].
Proof.
  rewrite Pair_subst; f_equal.
  exact (up_subst_fun_subst subst_fun up_ren_fun up_subst_fun σ B).
Qed.

End SigIdLaws.
