(** Reducibility of D5's unit type: types that reduce to [tUnit], and
    the reducible equality of their terms, which reduce to [tTt] or to
    neutrals. Unit has η, so any two such terms are related, as any two
    terms of the unit type are convertible.

    Source: Written here, in the form of the empty type's case
    (MLTTTarget.LogicalRelation.Definition.Empty, after LogRel-Coq at
    commit 9ca549d), with each side reducible on its own, as the
    functions of the Π case are, since η makes their conversion
    follow from their typing.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.

Section Unit.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record UnitRedTy (Γ : context) (A B : term) : Set := {
    UnitRedTy_redL : [Γ |- A :⤳*: tUnit] ;
    UnitRedTy_redR : [Γ |- B :⤳*: tUnit] ;
  }.

  Variable (Γ : context).

  (** A term of the unit type in weak-head normal form is reducible
      when it is [tTt] or a neutral. *)
  Inductive isLRUnit : term -> Prop :=
  | ttLRUnit : isLRUnit tTt
  | neLRUnit {n} :
      [Γ |- n : tUnit] -> [Γ |- n ~ n : tUnit] -> isLRUnit n.

  Inductive UnitRedTmEq (t u : term) : Prop :=
  | Build_UnitRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : tUnit])
      (redR : [Γ |- u :⤳*: nfR : tUnit])
      (unitL : isLRUnit nfL)
      (unitR : isLRUnit nfR).

End Unit.
