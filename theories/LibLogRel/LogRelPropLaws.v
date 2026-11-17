(** The laws of a Prop-valued logical relation that the introduction
    lemmas of D3 and D5 use, generic over the terms and over the
    relation: the escape of related types and terms into the
    declarative judgments, the symmetry, transitivity and left
    reflexivity of both relations, the conversion of related terms
    along related types, the irrelevance and cumulativity of levels,
    and the closure of related terms under typed reduction. Each system
    gives one instance, from the lemmas it proves of its own relation,
    and the library's LogRelIntro*Prop.v files take the class in place
    of these laws one by one. The laws that name no judgment, all but
    the escapes and the closure under reduction, are a class of their
    own, RedRelPER, which RedRelLaws extends and the Validity*Prop.v
    files and LogRelIntroLiftProp.v take; FundamentalSubstProp.v takes
    RedRelLaws. The weakening of related types and terms and the last
    variable, related to itself, are the class RedRelWkVar, which the
    Validity*Prop.v files take with RedRelLaws or RedRelPER, and the
    LogRelIntro*Prop.v files that read them with RedRelLaws.

    Source: Written here, collecting the hypotheses shared by the
    library's LogRelIntro*Prop.v files, themselves moved from D3's
    LogicalRelation/Introductions/ and its copy in MLTTTarget.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import WellWeakening.
Import UnscopedNotations.
Local Open Scope list_scope.

(** The laws that name no judgment: symmetry, left reflexivity and
    transitivity of related types; symmetry, transitivity, conversion
    and left reflexivity of related terms; the irrelevance of the level
    at which terms are related, given their type at the other; and the
    cumulativity of both relations. *)
Class RedRelPER {term : Set} (RedTyEq : nat -> list term -> term -> term -> Prop)
  (RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop) := {
  rr_ty_sym {l Γ A B} : RedTyEq l Γ A B -> RedTyEq l Γ B A ;
  rr_ty_refl_l {l Γ A B} : RedTyEq l Γ A B -> RedTyEq l Γ A A ;
  rr_tm_sym {l Γ t u A} : RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A ;
  rr_tm_trans {l Γ t u v A} :
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A ;
  rr_tm_conv {l l' Γ t u A B} :
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A ;
  rr_ty_trans {l l' Γ A B C} :
    RedTyEq l Γ A B -> RedTyEq l' Γ B C -> RedTyEq l Γ A C ;
  rr_tm_refl_l {l Γ t u A} : RedTmEq l Γ t u A A -> RedTmEq l Γ t t A A ;
  rr_tm_level {l l' Γ t u A} :
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A ;
  rr_ty_cumu {l l' Γ A B} : l <= l' -> RedTyEq l Γ A B -> RedTyEq l' Γ A B ;
  rr_tm_cumu {l l' Γ t u A} :
    l <= l' -> RedTmEq l Γ t u A A -> RedTmEq l' Γ t u A A
}.

Section LogRelPropLaws.
  Context {term : Set} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class RedRelLaws (RedTyEq : nat -> list term -> term -> term -> Prop)
    (RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop) := {
    rr_per :: RedRelPER RedTyEq RedTmEq ;
    rr_escape_ty {l Γ A B} : RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B) ;
    rr_escape_tm {l Γ t u A} :
      RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u) ;
    rr_tm_redSubst {l Γ A tl tr ul ur} : RedTmEq l Γ ul ur A A ->
      [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] -> RedTmEq l Γ tl tr A A
  }.

End LogRelPropLaws.

(** The weakening of related types and terms, and the last variable of
    a context related to itself at a reducible type convertible to its
    own. *)
Section LogRelPropWkVar.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {VarT : Var nat term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}.

  Class RedRelWkVar (RedTyEq : nat -> list term -> term -> term -> Prop)
    (RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop) := {
    rr_ty_wk {l Γ Δ A B} (ρ : Δ ≤ Γ) :
      [|- Δ] -> RedTyEq l Γ A B -> RedTyEq l Δ A⟨ρ⟩ B⟨ρ⟩ ;
    rr_tm_wk {l Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩ ;
    rr_var0 {l Γ A A'} : RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
      [Γ |- A] -> RedTmEq l (A :: Γ) (ids 0) (ids 0) A' A'
  }.

End LogRelPropWkVar.
