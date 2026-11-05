(** Five laws of substitution that the files generic over the terms
    assume: substitution respects pointwise equality of substitutions,
    substitutes for a variable, does nothing when it substitutes the
    variables, extends renaming, and two substitutions compose. Each
    system built from LogRel-Coq gives an instance from the lemmas its
    AutoSubst files generate (ext_term, varL'_term, instId'_term,
    rinstInst'_term and substSubst_term). A second class relates the
    functions that AutoSubst generates for a system's terms, its
    substitution and its liftings of renamings and substitutions, to
    the generic operations; the files generic over the terms take those
    functions as arguments, so that their statements name them as the
    systems' goals do; the generic operations satisfy it themselves,
    by SubstFunctionLaws_subst1, for the files that have no system's
    functions.

    Source: Written here, following the substitution lemmas that
    Autosubst 2 (Stark, Schäfer and Kaiser, CPP 2019) generates for
    LogRel-Coq's terms.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
Import UnscopedNotations.

Class SubstitutionLaws (term : Set) `{Ren1 (nat -> nat) term term}
  `{Subst1 (nat -> term) term term} `{Var nat term} := {
  subst_ext (σ τ : nat -> term) : σ =1 τ -> forall t : term, t[σ] = t[τ] ;
  subst_var (σ : nat -> term) (n : nat) : (ids n)[σ] = σ n ;
  subst_ids (t : term) : t[ids] = t ;
  ren_as_subst (ξ : nat -> nat) (t : term) : t⟨ξ⟩ = t[ξ >> ids] ;
  subst_comp (σ τ : nat -> term) (t : term) : t[σ][τ] = t[σ >> subst1 τ]
}.

Class SubstFunctionLaws (term : Set) `{Ren1 (nat -> nat) term term}
  `{Subst1 (nat -> term) term term} `{Var nat term}
  (subst_fun : (nat -> term) -> term -> term)
  (up_ren_fun : (nat -> nat) -> nat -> nat)
  (up_subst_fun : (nat -> term) -> nat -> term) := {
  subst_fun_eq (σ : nat -> term) (t : term) : subst_fun σ t = t[σ] ;
  up_ren_fun_eq (ξ : nat -> nat) : up_ren_fun ξ =1 up_ren ξ ;
  up_subst_fun_eq (σ : nat -> term) : up_subst_fun σ =1 ids 0 .: σ >> ren1 ↑
}.

(** The generic substitution and the liftings of renamings and
    substitutions themselves satisfy the second class, by computation;
    a file generic over the terms uses the lemmas stated with the
    functions at it. A definition, not an instance, so that resolution
    never offers it for a system's own functions. *)
Definition SubstFunctionLaws_subst1 {term : Set}
  `{Ren1 (nat -> nat) term term} `{Subst1 (nat -> term) term term}
  `{Var nat term} :
  SubstFunctionLaws term (fun σ t => t[σ]) up_ren
    (fun σ => ids 0 .: σ >> ren1 ↑).
Proof. split; reflexivity. Qed.
