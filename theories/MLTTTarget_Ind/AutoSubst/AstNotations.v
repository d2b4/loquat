(** The notation classes and printing notations for D5-Ind terms, the
    instances of LibLogRel's classes of substitution laws, and the
    rewriting instances and the [asimpl] tactic over them. The laws
    that [asimpl] rewrites with, the morphisms of renaming, substitution
    and [List.map], and [asimpl]'s rewriting steps are LibLogRel's
    (LibLogRel.Syntax.AsimplLaws), at this system's instance; the
    notations and the unfolding and computation steps name this
    system's functions.

    Source: Adapted from D5's file MLTTTarget/AutoSubst/AstNotations.v,
    itself adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024) at commit 9ca549d,
    as D5's file's header and ledger row record. The instances of
    SubstitutionLaws and SubstFunctionLaws are moved here from D5's
    Extra.v, so that [asimpl]'s laws are derived from them.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From Loquat.LibLogRel.AutoSubst Require Export core unscoped.
From Loquat.MLTTTarget_Ind.AutoSubst Require Export Ast AstSubst AstExt AstComp
  AstCompSubst AstLaws.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws.
From Loquat.LibLogRel.Syntax Require Export AsimplLaws.

Class Up_term X Y :=
    up_term : X -> Y.

#[global] Instance Subst_term : (Subst1 _ _ _) := @subst_term.

#[global] Instance Up_term_term : (Up_term _ _) := @up_term_term.

#[global] Instance Ren_term : (Ren1 _ _ _) := @ren_term.

#[global]
Instance VarInstance_term : (Var _ _) := @tRel.

Notation "s [ sigma_term ]" := (subst_term sigma_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__term" := up_term (only printing)  : subst_scope.

Notation "↑__term" := up_term_term (only printing)  : subst_scope.

Notation "s ⟨ xi_term ⟩" := (ren_term xi_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := tRel ( at level 1, only printing)  : subst_scope.

Notation "x '__term'" := (@ids _ _ VarInstance_term x)
( at level 5, format "x __term", only printing)  : subst_scope.

Notation "x '__term'" := (tRel x) ( at level 5, format "x __term")  :
subst_scope.

(** These terms satisfy the laws of substitution of LibLogRel's
    classes, and from them the laws that [asimpl] rewrites with
    (LibLogRel.Syntax.AsimplLaws), by which renaming, substitution and
    [List.map] respect pointwise equality. *)

#[global] Instance SubstitutionLaws_term : SubstitutionLaws term :=
  {| subst_ext := ext_term ; subst_var := varL'_term ;
     subst_ids := instId'_term ; ren_as_subst := rinstInst'_term ;
     subst_comp := substSubst_term |}.

#[global] Instance SubstFunctionLaws_term :
  SubstFunctionLaws term subst_term upRen_term_term up_term_term :=
  {| subst_fun_eq := fun _ _ => eq_refl ;
     up_ren_fun_eq := fun _ _ => eq_refl ;
     up_subst_fun_eq := fun _ _ => eq_refl |}.

#[global] Instance AsimplLaws_term : AsimplLaws tRel ren_term subst_term :=
  asimpl_laws_of ren_term (fun _ _ => eq_refl).

#[global] Instance subst_term_morphism :
  Proper (pointwise_relation _ eq ==> eq ==> eq) subst_term :=
  al_subst_morphism.
#[global] Instance subst_term_morphism2 :
  Proper (pointwise_relation _ eq ==> pointwise_relation _ eq) subst_term :=
  al_subst_morphism2.
#[global] Instance ren_term_morphism :
  Proper (pointwise_relation _ eq ==> eq ==> eq) ren_term :=
  al_ren_morphism.
#[global] Instance ren_term_morphism2 :
  Proper (pointwise_relation _ eq ==> pointwise_relation _ eq) ren_term :=
  al_ren_morphism2.

Ltac auto_unfold := repeat
                     unfold VarInstance_term, Var, ids, Ren_term, Ren1, ren1,
                      Up_term_term, Up_term, up_term, Subst_term, Subst1,
                      subst1.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_term, Var, ids,
                                            Ren_term, Ren1, ren1,
                                            Up_term_term, Up_term, up_term,
                                            Subst_term, Subst1, subst1
                                            in *.

Ltac asimpl' := asimpl_with AsimplLaws_term
  ltac:(unfold up_term_term, upRen_term_term, up_ren)
  ltac:(cbn [subst_term ren_term]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_term, Var, ids, Ren_term, Ren1, ren1,
                  Up_term_term, Up_term, up_term, Subst_term, Subst1, subst1
                  in *; asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_term_pointwise;
                  try setoid_rewrite rinstInst'_term.

#[global] Hint Opaque subst_term: rewrite.

#[global] Hint Opaque ren_term: rewrite.
