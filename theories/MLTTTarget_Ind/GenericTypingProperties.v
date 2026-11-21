(** The properties a typing instance of D5-Ind must have for the
    logical relation, first part: context and type formation, typing,
    and conversion of types and terms: D5's
    (MLTTTarget/GenericTypingProperties.v), at this system's terms,
    with the families' rules and their congruences, the classes
    FamilyRules of Families/Rules.v and FamilyCongruence of
    Families/Congruence.v, named here for this system's terms.
    The properties that mention no term constructor, those at Π, Σ
    and identity types, and those of the universes and codes come from
    LibLogRel, and this file re-exports them.

    Source: Adapted from D5's GenericTypingProperties.v, itself adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file theories/GenericTyping.v
    at commit 9ca549d. The names of the families' classes are written
    here.

    System: MLTTTarget_Ind. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget.Families Require Export Rules Congruence.
From Loquat.LibLogRel Require Export GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties SigIdTypeProperties
  SigIdTypingProperties SigIdConvTermProperties
  LevelFormers LevelTypingProperties.

(** The properties of type formation, typing and type and term
    conversion that mention no term constructor are generic over the
    terms and come from LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties and
    LibLogRel.ConvTermBaseProperties; the classes are named here for
    this system's terms. *)

Notation WfTypeBaseProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.WfTypeBaseProperties
    (term := term) (ta := ta)).
Notation TypingBaseProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.TypingBaseProperties
    (term := term) (ta := ta)).
Notation ConvTypeBaseProperties ta :=
  (Loquat.LibLogRel.ConvTypeBaseProperties.ConvTypeBaseProperties
    (term := term) (ta := ta)).
(** The properties of type formation and type conversion at Π, Σ and
    identity types are those of the systems with one universe and come
    from LibLogRel.SigIdTypeProperties; the classes
    WfTypeLevelProperties and ConvTypeLevelProperties, below, keep the
    universes, decodings and the types formed by a rule of their own. *)

Notation WfTypeProperties ta :=
  (Loquat.LibLogRel.SigIdTypeProperties.WfTypeProperties
    (term := term) (ta := ta)).
Notation ConvTypeProperties ta :=
  (Loquat.LibLogRel.SigIdTypeProperties.ConvTypeProperties
    (term := term) (ta := ta)).
(** The typing rules of variables and of the introductions and
    eliminations of Π, natural numbers, the empty type, Σ and identity
    types are those of the systems with one universe and come from
    LibLogRel.SigIdTypingProperties; the class
    TypingLevelProperties, below, keeps the typing of codes. *)

Notation TypingProperties ta :=
  (Loquat.LibLogRel.SigIdTypingProperties.TypingProperties
    (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)).
(** The conversion of neutrals, η for Π and Σ, and the conversion of
    zero, successors and reflexivity are those of the systems with one
    universe and come from LibLogRel.SigIdConvTermProperties; the
    class ConvTermLevelProperties, below, keeps the conversion of codes. *)

Notation ConvTermProperties ta :=
  (Loquat.LibLogRel.SigIdConvTermProperties.ConvTermProperties
    (term := term) (isPosType := isPosType) (ta := ta)).
Notation ConvTermBaseProperties ta :=
  (Loquat.LibLogRel.ConvTermBaseProperties.ConvTermBaseProperties
    (term := term) (ta := ta)).

(** The codes' formers, for LibLogRel.LevelFormers' classes. *)

#[export] Hint Extern 0 (HasCU _) => exact cU : typeclass_instances.
#[export] Hint Extern 0 (HasCNat _) => exact cNat : typeclass_instances.
#[export] Hint Extern 0 (HasCEmpty _) => exact cEmpty : typeclass_instances.
#[export] Hint Extern 0 (HasCProd _) => exact cProd : typeclass_instances.
#[export] Hint Extern 0 (HasCSig _) => exact cSig : typeclass_instances.
#[export] Hint Extern 0 (HasCId _) => exact cId : typeclass_instances.

(** The formation of the universes, the natural numbers, the empty
    type and the decodings, the typing of the codes and their lifts,
    and their conversions, come from LibLogRel.LevelTypingProperties;
    the classes are named here for this system's terms. *)

Notation WfTypeLevelProperties ta :=
  (Loquat.LibLogRel.LevelTypingProperties.WfTypeLevelProperties (term := term) (ta := ta)).
Notation TypingLevelProperties ta :=
  (Loquat.LibLogRel.LevelTypingProperties.TypingLevelProperties (term := term) (ta := ta)).
Notation ConvTypeLevelProperties ta :=
  (Loquat.LibLogRel.LevelTypingProperties.ConvTypeLevelProperties (term := term) (ta := ta)).
Notation ConvTermLevelProperties ta :=
  (Loquat.LibLogRel.LevelTypingProperties.ConvTermLevelProperties (term := term) (ta := ta)).

(** ** The unit type, booleans and sums, this system's own *)

Section GenericTyping.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class WfTypeSumProperties :=
  {
    wft_unit {Γ} :
      [ |- Γ ] ->
      [ Γ |- tUnit ] ;
    wft_bool {Γ} :
      [ |- Γ ] ->
      [ Γ |- tBool ] ;
    wft_sum {Γ} {A B} :
      [ Γ |- A ] ->
      [ Γ |- B ] ->
      [ Γ |- tSum A B ] ;
  }.

  Class TypingSumProperties :=
  {
    ty_tt {Γ} :
      [|- Γ] ->
      [Γ |- tTt : tUnit] ;
    ty_true {Γ} :
      [|- Γ] ->
      [Γ |- tTrue : tBool] ;
    ty_false {Γ} :
      [|- Γ] ->
      [Γ |- tFalse : tBool] ;
    ty_boolElim {Γ P ht hf b} :
      [Γ ,, tBool |- P ] ->
      [Γ |- ht : P[tTrue..]] ->
      [Γ |- hf : P[tFalse..]] ->
      [Γ |- b : tBool] ->
      [Γ |- tBoolElim P ht hf b : P[b..]] ;
    ty_inl {Γ A B a} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- a : A] ->
      [Γ |- tInl A B a : tSum A B] ;
    ty_inr {Γ A B b} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- b : B] ->
      [Γ |- tInr A B b : tSum A B] ;
    ty_sumElim {Γ A B P hl hr s} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, tSum A B |- P] ->
      [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ |- s : tSum A B] ->
      [Γ |- tSumElim A B P hl hr s : P[s..]] ;
    ty_cUnit {Γ l} :
      [|- Γ] ->
      [Γ |- cUnit l : U l] ;
    ty_cBool {Γ l} :
      [|- Γ] ->
      [Γ |- cBool l : U l] ;
    ty_cSum {Γ l a b} :
      [Γ |- a : U l] ->
      [Γ |- b : U l] ->
      [Γ |- cSum a b : U l] ;
  }.

  Class ConvTypeSumProperties :=
  {
    convty_unit {Γ} :
      [|- Γ] -> [Γ |- tUnit ≅ tUnit] ;
    convty_bool {Γ} :
      [|- Γ] -> [Γ |- tBool ≅ tBool] ;
    convty_sum {Γ A A' B B'} :
      [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- tSum A B ≅ tSum A' B'] ;
  }.

  Class ConvTermSumProperties :=
  {
    convtm_eta_unit {Γ t t'} :
      [Γ |- t : tUnit] ->
      [Γ |- t' : tUnit] ->
      [Γ |- t ≅ t' : tUnit] ;
    convtm_true {Γ} :
      [|- Γ] -> [Γ |- tTrue ≅ tTrue : tBool] ;
    convtm_false {Γ} :
      [|- Γ] -> [Γ |- tFalse ≅ tFalse : tBool] ;
    convtm_inl {Γ A A' B B' a a'} :
      [Γ |- A] -> [Γ |- B] ->
      [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- a ≅ a' : A] ->
      [Γ |- tInl A B a ≅ tInl A' B' a' : tSum A B] ;
    convtm_inr {Γ A A' B B' b b'} :
      [Γ |- A] -> [Γ |- B] ->
      [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- b ≅ b' : B] ->
      [Γ |- tInr A B b ≅ tInr A' B' b' : tSum A B] ;
    convtm_cUnit {Γ l} :
      [|- Γ] -> [Γ |- cUnit l ≅ cUnit l : U l] ;
    convtm_cBool {Γ l} :
      [|- Γ] -> [Γ |- cBool l ≅ cBool l : U l] ;
    convtm_cSum {Γ l a a' b b'} :
      [Γ |- a ≅ a' : U l] -> [Γ |- b ≅ b' : U l] ->
      [Γ |- cSum a b ≅ cSum a' b' : U l] ;
  }.

End GenericTyping.

(** The families' formation, constructors, eliminator and ι-rule, and
    their congruences, over a signature [Σ]: Families/Rules.v's and
    Families/Congruence.v's classes at this system's terms. *)
Notation FamilyRules ta Σ :=
  (Loquat.MLTTTarget.Families.Rules.FamilyRules (term := term) (ta := ta) Σ).
Notation FamilyCongruence ta Σ :=
  (Loquat.MLTTTarget.Families.Congruence.FamilyCongruence (term := term) (ta := ta) Σ).
