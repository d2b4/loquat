(** Reducibility of D5's empty type: types that reduce to [tEmpty], and
    the reducible equality of their terms, which reduce to convertible
    neutrals.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Empty.v at commit 9ca549d, its
    EmptyRedTy and EmptyRedTmEq, here in Prop.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Empty,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.

Section Empty.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record EmptyRedTy (Γ : context) (A B : term) : Set := {
    EmptyRedTy_redL : [Γ |- A :⤳*: tEmpty] ;
    EmptyRedTy_redR : [Γ |- B :⤳*: tEmpty] ;
  }.

  Inductive EmptyRedTmEq (Γ : context) (t u : term) : Prop :=
  | Build_EmptyRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : tEmpty])
      (redR : [Γ |- u :⤳*: nfR : tEmpty])
      (tyL : [Γ |- nfL : tEmpty])
      (tyR : [Γ |- nfR : tEmpty])
      (eq : [Γ |- nfL ~ nfR : tEmpty]).

End Empty.
