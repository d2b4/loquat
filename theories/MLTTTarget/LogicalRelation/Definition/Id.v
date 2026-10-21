(** Reducibility of D5's identity types: types that reduce to identity
    types with convertible parts, and the reducible equality of their
    terms, given the term relation of the carrier: reflexivities at
    terms related to both endpoints, and convertible neutrals.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Id.v at commit 9ca549d, its
    IdRedTyPack, IdPropEq and IdRedTmEq, with the reducibility pack of
    the carrier replaced by its term relation, which the logical
    relation's case for identity types takes as an argument, with the
    endpoints and the fact that it is a partial equivalence.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Id,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.

Section Id.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** [A] and [B] reduce to convertible identity types. *)
  Record IdRedTy (Γ : context) (A B : term) : Set := {
    IdRedTy_tyL : term ;
    IdRedTy_tyR : term ;
    IdRedTy_lhsL : term ;
    IdRedTy_lhsR : term ;
    IdRedTy_rhsL : term ;
    IdRedTy_rhsR : term ;
    IdRedTy_redL : [Γ |- A :⤳*: tId IdRedTy_tyL IdRedTy_lhsL IdRedTy_rhsL] ;
    IdRedTy_redR : [Γ |- B :⤳*: tId IdRedTy_tyR IdRedTy_lhsR IdRedTy_rhsR] ;
    IdRedTy_eq : [Γ |- tId IdRedTy_tyL IdRedTy_lhsL IdRedTy_rhsL ≅
      tId IdRedTy_tyR IdRedTy_lhsR IdRedTy_rhsR] ;
  }.

  Arguments IdRedTy_tyL {_ _ _} _.
  Arguments IdRedTy_tyR {_ _ _} _.
  Arguments IdRedTy_lhsL {_ _ _} _.
  Arguments IdRedTy_lhsR {_ _ _} _.
  Arguments IdRedTy_rhsL {_ _ _} _.
  Arguments IdRedTy_rhsR {_ _ _} _.

  (** The identity type on the left. *)
  Definition IdRedTy_outTy {Γ A B} (IA : IdRedTy Γ A B) : term :=
    tId (IdRedTy_tyL IA) (IdRedTy_lhsL IA) (IdRedTy_rhsL IA).

  Variables (Γ : context) (A B : term) (IA : IdRedTy Γ A B)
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
      IdPropEq (tRefl A' x) (tRefl A'' x')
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

Arguments IdRedTy_tyL {_ _ _ _ _ _ _} _.
Arguments IdRedTy_tyR {_ _ _ _ _ _ _} _.
Arguments IdRedTy_lhsL {_ _ _ _ _ _ _} _.
Arguments IdRedTy_lhsR {_ _ _ _ _ _ _} _.
Arguments IdRedTy_rhsL {_ _ _ _ _ _ _} _.
Arguments IdRedTy_rhsR {_ _ _ _ _ _ _} _.
Arguments IdPropEq {_ _ _ _ _ _ Γ A B} IA RT _ _.
Arguments IdRedTmEq {_ _ _ _ _ _ _ _ Γ A B} IA RT t u.
