(** Substitution through the eliminators of the natural numbers and of
    the empty type, generic over the terms. Each system instantiates the
    class, its fields holding by computation on its terms; the lemmas
    after it substitute the eliminators as the systems state it.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated substitution computes through these formers.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.PiLaws.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  PiLaws.

Open Scope asubst_scope.

(** The motive is under a binder, whose substitution takes the first
    variable to itself and shifts the others. *)
Class ElimLaws {term : Set} `{Rel : HasRel term}
  `{NatElim : HasNatElim term} `{EmptyElim : HasEmptyElim term}
  `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} := {
  NatElim_subst P hz hs n (σ : nat -> term) :
    (NatElim P hz hs n)[σ] =
    NatElim P[Rel 0 .: σ >> ren1 ↑] hz[σ] hs[σ] n[σ] ;
  EmptyElim_subst P n (σ : nat -> term) :
    (EmptyElim P n)[σ] = EmptyElim P[Rel 0 .: σ >> ren1 ↑] n[σ] }.

Section ElimLaws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{NatElim : HasNatElim term}
  `{EmptyElim : HasEmptyElim term}
  {ELaws : ElimLaws (Rel := Rel) (NatElim := NatElim) (EmptyElim := EmptyElim)}
  `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  (subst_fun : (nat -> term) -> term -> term)
  (up_ren_fun : (nat -> nat) -> nat -> nat)
  (up_subst_fun : (nat -> term) -> nat -> term)
  {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}.

(** ** The eliminators substituted, at the systems' lifting of
    substitutions *)

Lemma subst_natElim (P hz hs n : term) (σ : nat -> term) :
  (NatElim P hz hs n)[σ] = NatElim P[up_subst_fun σ] hz[σ] hs[σ] n[σ].
Proof.
  rewrite NatElim_subst; f_equal.
  exact (up_subst_fun_subst subst_fun up_ren_fun up_subst_fun σ P).
Qed.

Lemma subst_emptyElim (P n : term) (σ : nat -> term) :
  (EmptyElim P n)[σ] = EmptyElim P[up_subst_fun σ] n[σ].
Proof.
  rewrite EmptyElim_subst; f_equal.
  exact (up_subst_fun_subst subst_fun up_ren_fun up_subst_fun σ P).
Qed.

End ElimLaws.
