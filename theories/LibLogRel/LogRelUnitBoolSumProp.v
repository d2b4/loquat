(** The reducibility of the unit type, booleans and binary sums in Prop,
    for the logical relations of D5 and D5-Ind, generic over the terms:
    types that reduce to the unit type, to the booleans, or to
    convertible sums; and the reducible equality of their terms. Terms
    of the unit type reduce to [Tt] or to neutrals, each side on its
    own, since η makes their conversion follow from their typing;
    booleans reduce both to [BTrue], both to [BFalse], or to convertible
    neutrals; and terms of a sum, given the term relations of its two
    summands, reduce to injections on the same side of related terms,
    or to convertible neutrals. Each of those systems'
    LogicalRelation/Definition/Def.v re-exports these and names them
    for its formers.

    Source: Written here, in the forms of LibLogRel's LogRelEmptyProp
    (the unit type), LogRelNatProp (booleans, with no recursive case,
    so that the two relations need not be mutual) and LogRelIdProp
    (sums: a positive type whose summands' relations are parameters, as
    the carrier's relation is for identity types, holding in the
    context of the type rather than in each of its weakenings), which
    follow LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024) at commit 9ca549d. Moved here
    from D5's LogicalRelation/Definition/Unit.v, Bool.v and Sum.v, with
    the terms made a parameter and the formers implicit arguments
    (docs/plans/d5-families.md, part (i7e1)).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments SumFormers.

(** ** The unit type *)

Section Unit.
  Context {term : Set} `{Unit : HasUnit term} `{Tt : HasTt term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Record UnitRedTy (Γ : list term) (A B : term) : Set := {
    UnitRedTy_redL : [Γ |- A :⤳*: Unit] ;
    UnitRedTy_redR : [Γ |- B :⤳*: Unit] ;
  }.

  Variable (Γ : list term).

  (** A term of the unit type in weak-head normal form is reducible
      when it is [Tt] or a neutral. *)
  Inductive isLRUnit : term -> Prop :=
  | ttLRUnit : isLRUnit Tt
  | neLRUnit {n} :
      [Γ |- n : Unit] -> [Γ |- n ~ n : Unit] -> isLRUnit n.

  Inductive UnitRedTmEq (t u : term) : Prop :=
  | Build_UnitRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : Unit])
      (redR : [Γ |- u :⤳*: nfR : Unit])
      (unitL : isLRUnit nfL)
      (unitR : isLRUnit nfR).

End Unit.

(** ** Booleans *)

Section Bool.
  Context {term : Set} `{Bool : HasBool term} `{BTrue : HasTrue term}
    `{BFalse : HasFalse term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Record BoolRedTy (Γ : list term) (A B : term) : Set := {
    BoolRedTy_redL : [Γ |- A :⤳*: Bool] ;
    BoolRedTy_redR : [Γ |- B :⤳*: Bool] ;
  }.

  Variable (Γ : list term).

  Inductive BoolPropEq : term -> term -> Prop :=
  | trueReq : BoolPropEq BTrue BTrue
  | falseReq : BoolPropEq BFalse BFalse
  | boolNeReq {n n'} :
      [Γ |- n : Bool] -> [Γ |- n' : Bool] -> [Γ |- n ~ n' : Bool] ->
      BoolPropEq n n'.

  Inductive BoolRedTmEq (t u : term) : Prop :=
  | Build_BoolRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : Bool])
      (redR : [Γ |- u :⤳*: nfR : Bool])
      (eq : [Γ |- nfL ≅ nfR : Bool])
      (prop : BoolPropEq nfL nfR).

End Bool.

(** ** Binary sums *)

Section Sum.
  Context {term : Set} `{Sum : HasSum term} `{Inl : HasInl term} `{Inr : HasInr term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** [A] and [B] reduce to convertible sums, of [lhsL] and [rhsL] on
      the left and of [lhsR] and [rhsR] on the right. *)
  Record SumRedTy (Γ : list term) (A B : term) : Set := {
    SumRedTy_lhsL : term ;
    SumRedTy_lhsR : term ;
    SumRedTy_rhsL : term ;
    SumRedTy_rhsR : term ;
    SumRedTy_redL : [Γ |- A :⤳*: Sum SumRedTy_lhsL SumRedTy_rhsL] ;
    SumRedTy_redR : [Γ |- B :⤳*: Sum SumRedTy_lhsR SumRedTy_rhsR] ;
    SumRedTy_eq : [Γ |- Sum SumRedTy_lhsL SumRedTy_rhsL ≅
      Sum SumRedTy_lhsR SumRedTy_rhsR] ;
  }.

  Arguments SumRedTy_lhsL {_ _ _} _.
  Arguments SumRedTy_lhsR {_ _ _} _.
  Arguments SumRedTy_rhsL {_ _ _} _.
  Arguments SumRedTy_rhsR {_ _ _} _.

  (** The sum on the left. *)
  Definition SumRedTy_outTy {Γ A B} (SA : SumRedTy Γ A B) : term :=
    Sum (SumRedTy_lhsL SA) (SumRedTy_rhsL SA).

  Variables (Γ : list term) (A B : term) (SA : SumRedTy Γ A B)
    (RL RR : term -> term -> Prop).

  (** The injections carry the summands they were typed with, which
      are well formed and convertible to the sum's. *)
  Inductive SumPropEq : term -> term -> Prop :=
  | inlReq {A' A'' B' B'' a a'} :
      [Γ |- A'] -> [Γ |- A''] -> [Γ |- B'] -> [Γ |- B''] ->
      [Γ |- SumRedTy_lhsL SA ≅ A'] -> [Γ |- SumRedTy_lhsL SA ≅ A''] ->
      [Γ |- SumRedTy_rhsL SA ≅ B'] -> [Γ |- SumRedTy_rhsL SA ≅ B''] ->
      RL a a' ->
      SumPropEq (Inl A' B' a) (Inl A'' B'' a')
  | inrReq {A' A'' B' B'' b b'} :
      [Γ |- A'] -> [Γ |- A''] -> [Γ |- B'] -> [Γ |- B''] ->
      [Γ |- SumRedTy_lhsL SA ≅ A'] -> [Γ |- SumRedTy_lhsL SA ≅ A''] ->
      [Γ |- SumRedTy_rhsL SA ≅ B'] -> [Γ |- SumRedTy_rhsL SA ≅ B''] ->
      RR b b' ->
      SumPropEq (Inr A' B' b) (Inr A'' B'' b')
  | sumNeReq {n n'} :
      [Γ |- n : SumRedTy_outTy SA] ->
      [Γ |- n' : SumRedTy_outTy SA] ->
      [Γ |- n ~ n' : SumRedTy_outTy SA] ->
      SumPropEq n n'.

  Inductive SumRedTmEq (t u : term) : Prop :=
  | Build_SumRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : SumRedTy_outTy SA])
      (redR : [Γ |- u :⤳*: nfR : SumRedTy_outTy SA])
      (eq : [Γ |- nfL ≅ nfR : SumRedTy_outTy SA])
      (prop : SumPropEq nfL nfR).

End Sum.

Arguments SumRedTy_lhsL {_ _ _ _ _ _ _ _ _} _.
Arguments SumRedTy_lhsR {_ _ _ _ _ _ _ _ _} _.
Arguments SumRedTy_rhsL {_ _ _ _ _ _ _ _ _} _.
Arguments SumRedTy_rhsR {_ _ _ _ _ _ _ _ _} _.
Arguments SumPropEq {_ _ _ _ _ _ _ _ _ _ Γ A B} SA RL RR _ _.
Arguments SumRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ Γ A B} SA RL RR t u.
