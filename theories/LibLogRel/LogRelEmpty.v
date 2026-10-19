(** The reducibility of the empty type and of terms at it, for the
    logical relations of the systems built from LogRel-Coq, generic over
    the terms. Each system's LogicalRelation/Definition/Empty.v
    re-exports these records, names them for its empty type, and gives
    the access to their weak-head normal forms, whose proofs use its
    normal-form constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Empty.v at commit 9ca549d: the
    records EmptyRedTy and EmptyRedTmEq.
    Moved here from the copies of that file in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and the empty
    type made an implicit argument.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.LogRelNe.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments LogRelNe.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of empty type *)
Module EmptyRedTy.

  Record EmptyRedTy {term : Set} {Empty : term} `{ta : tag}
    `{!WfType term ta} `{!RedType term ta}
    {Γ : list term} {A B : term}
  : Set :=
  {
    redL : [Γ |- A :⤳*: Empty] ;
    redR : [Γ |- B :⤳*: Empty]
  }.

  Arguments EmptyRedTy {_ _ _ _ _}.

End EmptyRedTy.

Export EmptyRedTy(EmptyRedTy, Build_EmptyRedTy).

Module EmptyRedTmEq.

  Record EmptyRedTmEq {term : Set} {Empty : term} `{ta : tag}
    `{!Typing term ta} `{!ConvNeuConv term ta} `{!RedTerm term ta}
    {Γ : list term} {t u : term} : Set :=
    {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : Empty] ;
      redR : [Γ |- u :⤳*: nfR : Empty ] ;
      eq : NeNf.RedTmEq Γ Empty nfL nfR
  }.

  Arguments EmptyRedTmEq {_ _ _ _ _ _}.

End EmptyRedTmEq.

Export EmptyRedTmEq(EmptyRedTmEq,Build_EmptyRedTmEq).
