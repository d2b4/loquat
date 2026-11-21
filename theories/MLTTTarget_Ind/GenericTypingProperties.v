(** The properties a typing instance of D5-Ind must have for the
    logical relation, first part: context and type formation, typing,
    and conversion of types and terms: D5's
    (MLTTTarget/GenericTypingProperties.v), at this system's terms,
    with the families' rules and their congruences, the classes
    FamilyRules of Families/Rules.v and FamilyCongruence of
    Families/Congruence.v, named here for this system's terms.
    The properties that mention no term constructor, those at Π, Σ
    and identity types, those of the universes and codes, and those of
    the unit type, booleans and sums come from LibLogRel, and this file
    re-exports them.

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
  LevelFormers LevelTypingProperties SumFormers SumTypingProperties.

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

(** ** The unit type, booleans and sums *)

(** Their formers and codes, for LibLogRel.SumFormers' classes. *)

#[export] Hint Extern 0 (HasUnit _) => exact tUnit : typeclass_instances.
#[export] Hint Extern 0 (HasTt _) => exact tTt : typeclass_instances.
#[export] Hint Extern 0 (HasBool _) => exact tBool : typeclass_instances.
#[export] Hint Extern 0 (HasTrue _) => exact tTrue : typeclass_instances.
#[export] Hint Extern 0 (HasFalse _) => exact tFalse : typeclass_instances.
#[export] Hint Extern 0 (HasBoolElim _) => exact tBoolElim : typeclass_instances.
#[export] Hint Extern 0 (HasSum _) => exact tSum : typeclass_instances.
#[export] Hint Extern 0 (HasInl _) => exact tInl : typeclass_instances.
#[export] Hint Extern 0 (HasInr _) => exact tInr : typeclass_instances.
#[export] Hint Extern 0 (HasSumElim _) => exact tSumElim : typeclass_instances.
#[export] Hint Extern 0 (HasCUnit _) => exact cUnit : typeclass_instances.
#[export] Hint Extern 0 (HasCBool _) => exact cBool : typeclass_instances.
#[export] Hint Extern 0 (HasCSum _) => exact cSum : typeclass_instances.

(** Their formation, the typing of their constructors, eliminators and
    codes, and their conversions come from LibLogRel.SumTypingProperties;
    the classes are named here for this system's terms. *)

Notation WfTypeSumProperties ta :=
  (Loquat.LibLogRel.SumTypingProperties.WfTypeSumProperties (term := term) (ta := ta)).
Notation TypingSumProperties ta :=
  (Loquat.LibLogRel.SumTypingProperties.TypingSumProperties (term := term) (ta := ta)).
Notation ConvTypeSumProperties ta :=
  (Loquat.LibLogRel.SumTypingProperties.ConvTypeSumProperties (term := term) (ta := ta)).
Notation ConvTermSumProperties ta :=
  (Loquat.LibLogRel.SumTypingProperties.ConvTermSumProperties (term := term) (ta := ta)).

(** The families' formation, constructors, eliminator and ι-rule, and
    their congruences, over a signature [Σ]: Families/Rules.v's and
    Families/Congruence.v's classes at this system's terms. *)
Notation FamilyRules ta Σ :=
  (Loquat.MLTTTarget.Families.Rules.FamilyRules (term := term) (ta := ta) Σ).
Notation FamilyCongruence ta Σ :=
  (Loquat.MLTTTarget.Families.Congruence.FamilyCongruence (term := term) (ta := ta) Σ).
