(** The judgments of the fundamental lemma, for the Prop-valued logical
    relations of D3 and D5, generic over the terms and over the
    relation: a context is valid, and a type, a convertibility of types,
    a term or an equality of terms is valid at some level
    ([FundConProp] to [FundTmEqProp]), in ValidityProp's validity at the
    relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundCon, FundTy, FundTyEq,
    FundTm, FundTmEq). Moved here from D3's Fundamental/Definitions.v
    and its copy in MLTTTarget, with the terms and the relation made
    parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.

Section FundamentalDefProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Definition FundConProp (Γ : list term) : Prop := VCtxOk RedTyEq RedTmEq Γ.

  Definition FundTyProp (Γ : list term) (A : term) : Prop :=
    exists l, VTyEq RedTyEq RedTmEq l Γ A A.

  Definition FundTyEqProp (Γ : list term) (A B : term) : Prop :=
    exists l, VTyEq RedTyEq RedTmEq l Γ A B.

  Definition FundTmProp (Γ : list term) (A t : term) : Prop :=
    exists l, VTmEq RedTyEq RedTmEq l Γ t t A.

  Definition FundTmEqProp (Γ : list term) (A t u : term) : Prop :=
    exists l, VTmEq RedTyEq RedTmEq l Γ t u A.
End FundamentalDefProp.
