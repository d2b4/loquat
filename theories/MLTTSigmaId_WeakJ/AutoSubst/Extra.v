(** Notations for renaming and substitution on D2-W terms, the universe
    and arrow types as notations, substitution lemmas used throughout,
    and decidable equality of terms. Its notations name this system's
    constructors, its instances and abbreviations the functions and
    lemmas Autosubst generated for its terms, and its decidable equality
    is derived for them, so each system keeps its own copy of this file.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/AutoSubst/Extra.v at commit 9ca549d. Smpl is replaced by a
    redefinition of the refolding step. The notations and instance that
    mention no terms are in LibLogRel.AutoSubst.SubstNotations since
    2026-10-19. The substitution equations that mention no term
    constructor but the variables are in LibLogRel.Syntax.SubstLemmas
    since 2026-10-19, named here for these terms. Since 2026-11-04 the
    substitution of arrows, Π and Σ types is LibLogRel.Syntax.PiLaws's
    and LibLogRel.Syntax.SigIdLaws's, named here, and arr_ren1, which
    nothing used, is deleted. Since 2026-11-04 these terms instantiate
    LibLogRel.Syntax.ElimSuccLaws's class at elimSuccHypTy.

    System: MLTTSigmaId_WeakJ. Layer: syntax.
    Dependencies: LibLogRel.AutoSubst.core, LibLogRel.AutoSubst.unscoped,
    LibLogRel.AutoSubst.SubstNotations,
    LibLogRel.Syntax.SubstitutionLaws, LibLogRel.Syntax.PiLaws,
    LibLogRel.Syntax.SigIdLaws, LibLogRel.Syntax.BaseFormerLaws,
    LibLogRel.Syntax.ElimSuccLaws, LibLogRel.Syntax.ElimLaws,
    LibLogRel.Syntax.SubstLemmas,
    MLTTSigmaId_WeakJ.AutoSubst.AstNotations, LibLogRel.Syntax.BasicAst,
    LibLogRel.Utils, LibLogRel.Tactics, Stdlib, Equations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool List.
From Equations Require Import Equations.
From Loquat.LibLogRel.AutoSubst Require Export core unscoped.
From Loquat.MLTTSigmaId_WeakJ.AutoSubst Require Export AstNotations.
From Loquat.LibLogRel.AutoSubst Require Export SubstNotations.
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.LibLogRel.Syntax Require Import BasicAst.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws PiLaws
  SigIdLaws BaseFormerLaws ElimSuccLaws ElimLaws.
From Loquat.LibLogRel.Syntax Require Export SubstLemmas.

(* Export UnscopedNotations.
#[global] Open Scope subst_scope. *)

Notation "s [ t ]⇑" := (subst_term (scons t (shift >> tRel)) s) (at level 7, left associativity, format "s '/' [ t ]⇑") : asubst_scope.

Notation U := (tSort set).
Notation "'eta_expand' f" := (tApp f⟨↑⟩ (tRel 0)) (at level 40, only parsing).

Ltac fold_autosubst :=
    fold ren_term ;
    fold subst_term.

Ltac change_autosubst :=
    change ren_term with (@ren1 _ _ _ Ren_term) in * ;
    change subst_term with (@subst1 _ _ _ Subst_term) in *;
    change (fun i => (?σ i)⟨?ρ⟩) with (@ren1 _ _ _ Ren1_subst ρ σ) in *.

Ltac refold_step ::= first [ progress change_autosubst | progress fold_autosubst ].

(* Ideally, we'd like Ren_term to not be there, and ren_term to be directly the Ren1 instance… *)
Arguments Ren_term _ _ /.

Notation arr A B := (tProd A B⟨↑⟩).
Notation comp A f g := (tLambda A (tApp f⟨↑⟩ (tApp g⟨↑⟩ (tRel 0)))).
Notation idterm A  := (tLambda A (tRel 0)).

(** These terms satisfy the substitution laws that the files of
    LibLogRel generic over the terms assume, and AutoSubst's functions
    on them are the generic operations. *)

#[global] Instance SubstitutionLaws_term : SubstitutionLaws term :=
  {| subst_ext := ext_term ; subst_var := varL'_term ;
     subst_ids := instId'_term ; ren_as_subst := rinstInst'_term ;
     subst_comp := substSubst_term |}.

#[global] Instance SubstFunctionLaws_term :
  SubstFunctionLaws term subst_term upRen_term_term up_term_term :=
  {| subst_fun_eq := fun _ _ => eq_refl ;
     up_ren_fun_eq := fun _ _ => eq_refl ;
     up_subst_fun_eq := fun _ _ => eq_refl |}.

(** These terms satisfy the laws of renaming and substitution through
    variables, Π types, abstraction and application, by computation. *)

#[global] Instance PiLaws_term : PiLaws (term := term) (Rel := tRel)
  (Prod := tProd) (Lam := tLambda) (App := tApp).
Proof. split; reflexivity. Qed.

(** These terms satisfy the laws of renaming and substitution through
    Σ and identity types, by computation. *)

#[global] Instance SigIdLaws_term : SigIdLaws (term := term) (Rel := tRel)
  (Sig := tSig) (Pair := tPair) (Fst := tFst) (Snd := tSnd) (Id := tId)
  (Refl := tRefl) (IdElim := tIdElim).
Proof. split; reflexivity. Qed.

(** These terms satisfy the laws of renaming through the universe, the
    natural numbers, zero, the successor and the empty type, and of
    substitution through all but the successor, by computation. *)

#[global] Instance BaseFormerLaws_term : BaseFormerLaws (term := term) (U := U)
  (Nat := tNat) (Zero := tZero) (Succ := tSucc) (Empty := tEmpty).
Proof. split; reflexivity. Qed.

(** These terms satisfy the laws of substitution through the
    eliminators of the natural numbers and of the empty type, by
    computation. *)

#[global] Instance ElimLaws_term : ElimLaws (term := term) (Rel := tRel)
  (NatElim := tNatElim) (EmptyElim := tEmptyElim).
Proof. split; reflexivity. Qed.

(** Arrows and Π types substituted, by LibLogRel.Syntax.PiLaws. *)
Notation subst_arr :=
  (@Loquat.LibLogRel.Syntax.PiLaws.subst_arr term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term tRel tProd tLambda tApp PiLaws_term).
Notation subst_prod :=
  (@Loquat.LibLogRel.Syntax.PiLaws.subst_prod term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term tRel tProd tLambda tApp PiLaws_term
     subst_term upRen_term_term up_term_term SubstFunctionLaws_term).
Notation subst_sig :=
  (@Loquat.LibLogRel.Syntax.SigIdLaws.subst_sig term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term tRel tSig tPair tFst tSnd tId tRefl tIdElim SigIdLaws_term
     tProd tLambda tApp PiLaws_term
     subst_term upRen_term_term up_term_term SubstFunctionLaws_term).

(** The substitution equations of LibLogRel.Syntax.SubstLemmas, with
    these terms filled in, so that rewriting with them finds them. *)
Notation shift_up_eq :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.shift_up_eq term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation shift_one_eq :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.shift_one_eq term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation up_single_subst :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.up_single_subst term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation eta_up_single_subst :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.eta_up_single_subst term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation subst_rel :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.subst_rel term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation singleSubstComm :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.singleSubstComm term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation singleSubstComm' :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.singleSubstComm' term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation up_liftSubst_eq :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.up_liftSubst_eq term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation liftSubst_scons_eq :=
  (@Loquat.LibLogRel.Syntax.SubstLemmas.liftSubst_scons_eq term Ren_term Subst_term
     VarInstance_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).

Definition elimSuccHypTy P :=
  tProd tNat (arr P P[tSucc (tRel 0)]⇑).

(** These terms satisfy the law of the type of the successor case, and
    substitute through the successor, by computation. *)

#[global] Instance ElimSuccHypLaws_term : ElimSuccHypLaws (term := term)
  (Rel := tRel) (Prod := tProd) (Nat := tNat) (Succ := tSucc) elimSuccHypTy.
Proof. split; reflexivity. Qed.

Equations Derive NoConfusion EqDec for sort.
Equations Derive NoConfusion Subterm EqDec for term.
