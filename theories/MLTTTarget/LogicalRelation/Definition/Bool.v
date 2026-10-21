(** Reducibility of D5's booleans: types that reduce to [tBool], and the
    reducible equality of their terms, which reduce both to [tTrue],
    both to [tFalse], or to convertible neutrals.

    Source: Written here, in the form of the natural numbers' case
    (MLTTTarget.LogicalRelation.Definition.Nat, after LogRel-Coq at
    commit 9ca549d, its NatRedTy, NatRedTmEq and NatPropEq), with no
    recursive case, so that the two relations need not be mutual.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.

Section Bool.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record BoolRedTy (Γ : context) (A B : term) : Set := {
    BoolRedTy_redL : [Γ |- A :⤳*: tBool] ;
    BoolRedTy_redR : [Γ |- B :⤳*: tBool] ;
  }.

  Variable (Γ : context).

  Inductive BoolPropEq : term -> term -> Prop :=
  | trueReq : BoolPropEq tTrue tTrue
  | falseReq : BoolPropEq tFalse tFalse
  | boolNeReq {n n'} :
      [Γ |- n : tBool] -> [Γ |- n' : tBool] -> [Γ |- n ~ n' : tBool] ->
      BoolPropEq n n'.

  Inductive BoolRedTmEq (t u : term) : Prop :=
  | Build_BoolRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : tBool])
      (redR : [Γ |- u :⤳*: nfR : tBool])
      (eq : [Γ |- nfL ≅ nfR : tBool])
      (prop : BoolPropEq nfL nfR).

End Bool.
