(** The three forms of inductive families in D5-Ind's terms: the
    instances of the classes of Families/Schema.v that name them, and of
    Families/SchemaLaws.v's class of their laws under substitution,
    which hold by computation.

    Source: Written here, for the assembly of D5-Ind
    (docs/plans/d5-families.md, part (i7a)).

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT. *)

From Loquat.MLTTTarget_Ind.AutoSubst Require Import Ast AstNotations.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws.

(** As for the formers of LibLogRel's TermFormers, each instance gives
    the constructor itself, so that an elaborated term mentions it. *)
#[export] Hint Extern 0 (HasInd _) => exact tInd : typeclass_instances.
#[export] Hint Extern 0 (HasCon _) => exact tCon : typeclass_instances.
#[export] Hint Extern 0 (HasElim _) => exact tElim : typeclass_instances.

#[export] Instance FamilyLaws_term :
  FamilyLaws (term := term) (Ind := tInd) (Con := tCon) (Elim := tElim) := {
  Ind_subst _ _ _ _ := eq_refl ;
  Con_subst _ _ _ _ _ := eq_refl ;
  Elim_subst _ _ _ _ _ _ _ := eq_refl }.
