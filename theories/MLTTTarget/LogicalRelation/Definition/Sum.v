(** Reducibility of D5's binary sums: types that reduce to convertible
    sums, and the reducible equality of their terms, which reduce to
    injections on the same side of related terms, or to convertible
    neutrals, given the term relations of the two summands.

    Source: Written here, in the form of the identity types' case
    (MLTTTarget.LogicalRelation.Definition.Id, after LogRel-Coq at
    commit 9ca549d, its IdRedTyPack, IdPropEq and IdRedTmEq): a
    positive type whose summands' relations are parameters, as the
    carrier's relation is for identity types, holding in the context
    of the type rather than in each of its weakenings.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.

Section Sum.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** [A] and [B] reduce to convertible sums, of [lhsL] and [rhsL] on
      the left and of [lhsR] and [rhsR] on the right. *)
  Record SumRedTy (Γ : context) (A B : term) : Set := {
    SumRedTy_lhsL : term ;
    SumRedTy_lhsR : term ;
    SumRedTy_rhsL : term ;
    SumRedTy_rhsR : term ;
    SumRedTy_redL : [Γ |- A :⤳*: tSum SumRedTy_lhsL SumRedTy_rhsL] ;
    SumRedTy_redR : [Γ |- B :⤳*: tSum SumRedTy_lhsR SumRedTy_rhsR] ;
    SumRedTy_eq : [Γ |- tSum SumRedTy_lhsL SumRedTy_rhsL ≅
      tSum SumRedTy_lhsR SumRedTy_rhsR] ;
  }.

  Arguments SumRedTy_lhsL {_ _ _} _.
  Arguments SumRedTy_lhsR {_ _ _} _.
  Arguments SumRedTy_rhsL {_ _ _} _.
  Arguments SumRedTy_rhsR {_ _ _} _.

  (** The sum on the left. *)
  Definition SumRedTy_outTy {Γ A B} (SA : SumRedTy Γ A B) : term :=
    tSum (SumRedTy_lhsL SA) (SumRedTy_rhsL SA).

  Variables (Γ : context) (A B : term) (SA : SumRedTy Γ A B)
    (RL RR : term -> term -> Prop).

  (** The injections carry the summands they were typed with, which
      are well formed and convertible to the sum's. *)
  Inductive SumPropEq : term -> term -> Prop :=
  | inlReq {A' A'' B' B'' a a'} :
      [Γ |- A'] -> [Γ |- A''] -> [Γ |- B'] -> [Γ |- B''] ->
      [Γ |- SumRedTy_lhsL SA ≅ A'] -> [Γ |- SumRedTy_lhsL SA ≅ A''] ->
      [Γ |- SumRedTy_rhsL SA ≅ B'] -> [Γ |- SumRedTy_rhsL SA ≅ B''] ->
      RL a a' ->
      SumPropEq (tInl A' B' a) (tInl A'' B'' a')
  | inrReq {A' A'' B' B'' b b'} :
      [Γ |- A'] -> [Γ |- A''] -> [Γ |- B'] -> [Γ |- B''] ->
      [Γ |- SumRedTy_lhsL SA ≅ A'] -> [Γ |- SumRedTy_lhsL SA ≅ A''] ->
      [Γ |- SumRedTy_rhsL SA ≅ B'] -> [Γ |- SumRedTy_rhsL SA ≅ B''] ->
      RR b b' ->
      SumPropEq (tInr A' B' b) (tInr A'' B'' b')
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

Arguments SumRedTy_lhsL {_ _ _ _ _ _ _} _.
Arguments SumRedTy_lhsR {_ _ _ _ _ _ _} _.
Arguments SumRedTy_rhsL {_ _ _ _ _ _ _} _.
Arguments SumRedTy_rhsR {_ _ _ _ _ _ _} _.
Arguments SumPropEq {_ _ _ _ _ _ Γ A B} SA RL RR _ _.
Arguments SumRedTmEq {_ _ _ _ _ _ _ _ Γ A B} SA RL RR t u.
