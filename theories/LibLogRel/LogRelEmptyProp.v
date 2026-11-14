(** The reducibility of the empty type and of terms at it, in Prop, for
    the logical relations of D3 and D5, generic over the terms: types
    that reduce to the empty type, and terms that reduce to convertible
    neutrals. Each of those systems' LogicalRelation/Definition/Empty.v
    re-exports these and names them for its empty type.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Empty.v at commit 9ca549d, its
    EmptyRedTy and EmptyRedTmEq, here in Prop. Moved here from the
    copies of that file in MLTTUniverses and MLTTTarget, with the terms
    made a parameter and the empty type made an implicit argument.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments.

Section Empty.
  Context {term : Set} {Empty : term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Record EmptyRedTy (Γ : list term) (A B : term) : Set := {
    EmptyRedTy_redL : [Γ |- A :⤳*: Empty] ;
    EmptyRedTy_redR : [Γ |- B :⤳*: Empty] ;
  }.

  Inductive EmptyRedTmEq (Γ : list term) (t u : term) : Prop :=
  | Build_EmptyRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : Empty])
      (redR : [Γ |- u :⤳*: nfR : Empty])
      (tyL : [Γ |- nfL : Empty])
      (tyR : [Γ |- nfR : Empty])
      (eq : [Γ |- nfL ~ nfR : Empty]).

End Empty.
