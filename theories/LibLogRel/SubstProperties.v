(** The properties of the declarative judgments that LibLogRel's
    lemmas on substitution and context conversion (SubstBasics,
    SubstStability, SubstSingle) take as hypotheses, as classes, for
    the systems built from LogRel-Coq, generic over the terms and over
    the judgments of one tag, in three groups: the basic ones (the
    typing of a variable, the inversion of a context extension, and
    the reflexivity of type and term conversion), the substitution
    theorem at a well-typed substitution, and its conversions at
    convertible substitutions. Each system gives one instance of each
    from its declarative rules and its substitution theorem.

    Source: Written here, following the owner's note of 2026-11-16 on
    the (p6) pattern (docs/process/decisions.md, item 2); the
    properties are the premises that LogRel-Coq's
    theories/TypingProperties/SubstConsequences.v (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024, commit 9ca549d) takes from the declarative rules and its
    class TypingSubst.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils JudgmentNotations
  GenericJudgments.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import ContextAccess.
Import UnscopedNotations.

Section SubstProperties.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}.

  (** The basic group: the typing of a variable, the inversion of a
      context extension, and the reflexivity of type and term
      conversion. *)
  Class SubstBaseProperties :=
  {
    sbp_var : forall Γ n A, [|- Γ] -> in_ctx Γ n A -> [Γ |- ids n : A] ;
    sbp_cons : forall Γ A, [|- Γ,, A] -> [|- Γ] × [Γ |- A] ;
    sbp_tyrefl : forall Γ A, [Γ |- A] -> [Γ |- A ≅ A] ;
    sbp_tmrefl : forall Γ t A, [Γ |- t : A] -> [Γ |- t ≅ t : A] ;
  }.

  (** The substitution theorem at a well-typed substitution. *)
  Class SubstTheoremProperties :=
  {
    sbp_ty : forall Γ Δ σ A,
      [|- Δ] -> [Δ |-s σ : Γ] -> [Γ |- A] -> [Δ |- A[σ]] ;
    sbp_tm : forall Γ Δ σ A t,
      [|- Δ] -> [Δ |-s σ : Γ] -> [Γ |- t : A] -> [Δ |- t[σ] : A[σ]] ;
    sbp_tyeq : forall Γ Δ σ A B,
      [|- Δ] -> [Δ |-s σ : Γ] -> [Γ |- A ≅ B] -> [Δ |- A[σ] ≅ B[σ]] ;
    sbp_tmeq : forall Γ Δ σ A t u,
      [|- Δ] -> [Δ |-s σ : Γ] -> [Γ |- t ≅ u : A] ->
      [Δ |- t[σ] ≅ u[σ] : A[σ]] ;
  }.

  (** The conversions of the substitution theorem at convertible
      substitutions. *)
  Class SubstConvProperties :=
  {
    sbp_tyconv : forall Γ Δ σ σ' A B,
      [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] -> [Γ |- A ≅ B] -> [Δ |- A[σ] ≅ B[σ']] ;
    sbp_tmconv : forall Γ Δ σ σ' A t u,
      [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] -> [Γ |- t ≅ u : A] ->
      [Δ |- t[σ] ≅ u[σ'] : A[σ]] ;
  }.

End SubstProperties.
