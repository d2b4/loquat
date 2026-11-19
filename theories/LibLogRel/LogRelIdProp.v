(** The reducibility of identity types in Prop, for the logical
    relations of D3 and D5, generic over the terms: types that reduce to
    identity types with convertible parts, and the reducible equality of
    their terms, given the term relation of the carrier: reflexivities
    at terms related to both endpoints, and convertible neutrals. Each
    of those systems' LogicalRelation/Definition/Def.v re-exports these
    and names them for its identity types and reflexivity.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Id.v at commit 9ca549d, its
    IdRedTyPack, IdPropEq and IdRedTmEq, with the reducibility pack of
    the carrier replaced by its term relation, which the logical
    relation's case for identity types takes as an argument, with the
    endpoints and the fact that it is a partial equivalence. Moved here
    from the copies of D3's LogicalRelation/Definition/Id.v in
    MLTTUniverses and MLTTTarget, with the terms made a parameter and
    identity types and reflexivity made implicit arguments. LogRelId.v
    declares IdPropEq and IdRedTmEq in Type, for D1, D2 and D2-W, in
    its module IdRedTmEq.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments.

Section Id.
  Context {term : Set} {Id : term -> term -> term -> term} {Refl : term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** [A] and [B] reduce to convertible identity types. *)
  Record IdRedTy (Γ : list term) (A B : term) : Set := {
    IdRedTy_tyL : term ;
    IdRedTy_tyR : term ;
    IdRedTy_lhsL : term ;
    IdRedTy_lhsR : term ;
    IdRedTy_rhsL : term ;
    IdRedTy_rhsR : term ;
    IdRedTy_redL : [Γ |- A :⤳*: Id IdRedTy_tyL IdRedTy_lhsL IdRedTy_rhsL] ;
    IdRedTy_redR : [Γ |- B :⤳*: Id IdRedTy_tyR IdRedTy_lhsR IdRedTy_rhsR] ;
    IdRedTy_eq : [Γ |- Id IdRedTy_tyL IdRedTy_lhsL IdRedTy_rhsL ≅
      Id IdRedTy_tyR IdRedTy_lhsR IdRedTy_rhsR] ;
  }.

  Arguments IdRedTy_tyL {_ _ _} _.
  Arguments IdRedTy_tyR {_ _ _} _.
  Arguments IdRedTy_lhsL {_ _ _} _.
  Arguments IdRedTy_lhsR {_ _ _} _.
  Arguments IdRedTy_rhsL {_ _ _} _.
  Arguments IdRedTy_rhsR {_ _ _} _.

  (** The identity type on the left. *)
  Definition IdRedTy_outTy {Γ A B} (IA : IdRedTy Γ A B) : term :=
    Id (IdRedTy_tyL IA) (IdRedTy_lhsL IA) (IdRedTy_rhsL IA).

  Variables (Γ : list term) (A B : term) (IA : IdRedTy Γ A B)
    (RT : term -> term -> Prop).

  Inductive IdPropEq : term -> term -> Prop :=
  | reflReq {A' A'' x x'} :
      [Γ |- A'] ->
      [Γ |- A''] ->
      [Γ |- x : A'] ->
      [Γ |- x' : A''] ->
      [Γ |- IdRedTy_tyL IA ≅ A'] ->
      [Γ |- IdRedTy_tyL IA ≅ A''] ->
      RT (IdRedTy_lhsL IA) x ->
      RT (IdRedTy_lhsL IA) x' ->
      RT (IdRedTy_rhsL IA) x ->
      RT (IdRedTy_rhsL IA) x' ->
      IdPropEq (Refl A' x) (Refl A'' x')
  | neReq {n n'} :
      [Γ |- n : IdRedTy_outTy IA] ->
      [Γ |- n' : IdRedTy_outTy IA] ->
      [Γ |- n ~ n' : IdRedTy_outTy IA] ->
      IdPropEq n n'.

  Inductive IdRedTmEq (t u : term) : Prop :=
  | Build_IdRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : IdRedTy_outTy IA])
      (redR : [Γ |- u :⤳*: nfR : IdRedTy_outTy IA])
      (eq : [Γ |- nfL ≅ nfR : IdRedTy_outTy IA])
      (prop : IdPropEq nfL nfR).

End Id.

Arguments IdRedTy_tyL {_ _ _ _ _ _ _ _ _} _.
Arguments IdRedTy_tyR {_ _ _ _ _ _ _ _ _} _.
Arguments IdRedTy_lhsL {_ _ _ _ _ _ _ _ _} _.
Arguments IdRedTy_lhsR {_ _ _ _ _ _ _ _ _} _.
Arguments IdRedTy_rhsL {_ _ _ _ _ _ _ _ _} _.
Arguments IdRedTy_rhsR {_ _ _ _ _ _ _ _ _} _.
Arguments IdPropEq {_ _ _ _ _ _ _ _ _ Γ A B} IA RT _ _.
Arguments IdRedTmEq {_ _ _ _ _ _ _ _ _ _ _ Γ A B} IA RT t u.
