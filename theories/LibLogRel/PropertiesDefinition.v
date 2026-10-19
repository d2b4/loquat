(** Abstract properties of the typing judgments of the systems built
    from LogRel-Coq that mention the terms only through the judgment
    classes of LibLogRel.JudgmentNotations and the normal-form
    predicates: completeness of type reduction and of neutral
    conversion, weak-head and deep normalisation, and implication
    between two instances. Each system's
    TypingProperties/PropertiesDefinition.v re-exports them beside its
    properties that mention term constructors, and names them for its
    terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/PropertiesDefinition.v at commit 9ca549d:
    the classes TypeReductionComplete, ConvNeutralConv, Normalisation,
    DeepNormalisation, ConvImplies and TypingImplies. Moved here from the copies of that file in MLTT,
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the normal-form predicates, the reduction and deep
    normalisation made implicit arguments.

    System: LibLogRel. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.JudgmentNotations,
    LibLogRel.NormalisationDefinition.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils JudgmentNotations
  NormalisationDefinition.

Section Properties.

  Context {term : Set} {isType whne : term -> Type}
    {red : term -> term -> Set} {whnf : term -> Set}
    {dnorm_tm : list term -> term -> term -> Set}
    {dnorm_ty : list term -> term -> Set} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** Reduction is complete for type conversion: if a
    type is convertible to a whnf, then it also reduces
    to a whnf. *)
  Class TypeReductionComplete :=
  {
    red_ty_complete_l (Γ : list term) (T T' : term) :
      isType T ->
      [Γ |- T ≅ T'] ->
      ∑ T'', [Γ |- T' ⤳* T''] × isType T'' ;
    red_ty_complete_r (Γ : list term) (T T' : term) :
      isType T' ->
      [Γ |- T ≅ T'] ->
      ∑ T'', [Γ |- T ⤳* T''] × isType T'' ;
  }.

  (** Convertible neutrals are related by neutral conversion. *)
  Class ConvNeutralConv :=
  {
    conv_neu_conv (Γ : list term) T n n' :
      whne n -> whne n' ->
      [Γ |- n ≅ n' : T] ->
      [Γ |- n ~ n' : T]
  }.

  (** ** Normalisation *)

  Class Normalisation :=
  {
    tm_norm {Γ A t} : [Γ |- t : A] -> @normalising term red whnf t ;
    ty_norm {Γ A} : [Γ |- A] -> @normalising term red whnf A ;
  }.

  Class DeepNormalisation :=
  {
    tm_dnorm {Γ A t} : [Γ |- t : A] -> dnorm_tm Γ A t ;
    ty_dnorm {Γ A} : [Γ |- A] -> dnorm_ty Γ A ;
  }.

  Context `{ta' : tag}
    `{!WfContext term ta'} `{!WfType term ta'} `{!Typing term ta'}
    `{!ConvType term ta'} `{!ConvTerm term ta'}.

  (** ** Implication between two different instances *)

  Class ConvImplies := {
    ty_conv_compl (Γ : list term) A A' : [Γ |-[ta] A ≅ A'] -> [Γ |-[ta'] A ≅ A'] ;
    tm_conv_compl (Γ : list term) A t t' : [Γ |-[ta] t ≅ t' : A] -> [Γ |-[ta'] t ≅ t' : A] ;
  }.

  Class TypingImplies := {
    ty_compl (Γ : list term) A : [Γ |-[ta] A] -> [Γ |-[ta'] A] ;
    tm_compl (Γ : list term) A t : [Γ |-[ta] t : A] -> [Γ |-[ta'] t : A] ;
  }.

End Properties.

Arguments TypeReductionComplete {_ _} _ {_ _}.
Arguments ConvNeutralConv {_ _} _ {_ _}.
Arguments Normalisation {_ _ _} _ {_ _}.
Arguments DeepNormalisation {_ _ _} _ {_ _}.
Arguments ConvImplies {_} _ {_ _} _ {_ _}.
Arguments TypingImplies {_} _ {_ _} _ {_ _}.
