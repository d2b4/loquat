(** The reducibility of neutral types, and of neutral terms at a type
    and at an arbitrary type, for the logical relations of the systems
    built from LogRel-Coq, generic over the terms. Each system's
    LogicalRelation/Definition/Ne.v re-exports these records, names
    them for its universe, and gives the access to their weak-head
    normal forms, whose proofs use its normal-form constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Ne.v at commit 9ca549d: the
    records neRedTy, neRedTmEq and NeNf.RedTmEq and the lemma
    NeNf.conv_. Moved here from the copies of that file in MLTT,
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the universe made an implicit argument, and with NeNf.conv_
    asking only the properties of typing and neutral conversion that
    mention no term constructor.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.AutoSubst,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.TypingBaseProperties,
    LibLogRel.ConvNeuBaseProperties.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments
  TypingBaseProperties ConvNeuBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of neutral types *)

Module neRedTy.

  Record neRedTy {term : Set} {U : term} `{ta : tag}
    `{!WfType term ta} `{!ConvNeuConv term ta} `{!RedType term ta}
    {Γ : list term} {A B : term}
  : Set := {
    tyL : term;
    redL : [ Γ |- A :⤳*: tyL];
    tyR : term;
    redR : [ Γ |- B :⤳*: tyR];
    eq : [ Γ |- tyL ~ tyR : U] ;
  }.

  Arguments neRedTy {_ _ _ _ _ _}.

End neRedTy.

Export neRedTy(neRedTy, Build_neRedTy).

Module neRedTmEq.

  Record neRedTmEq {term : Set} {U : term} `{ta : tag}
    `{!WfType term ta} `{!RedType term ta}
    `{!Typing term ta} `{!ConvType term ta} `{!ConvTerm term ta}
    `{!ConvNeuConv term ta} `{!RedTerm term ta}
    {Γ : list term} {A B : term} {R : neRedTy.neRedTy (U := U) Γ A B} {t u : term}
  : Set := {
    termL     : term;
    termR     : term;
    redL      : [ Γ |- t :⤳*: termL : R.(neRedTy.tyL) ];
    redR      : [ Γ |- u :⤳*: termR : R.(neRedTy.tyL) ];
    eq : [ Γ |- termL ~ termR : R.(neRedTy.tyL)] ;
  }.

  Arguments neRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _.

End neRedTmEq.

Export neRedTmEq(neRedTmEq, Build_neRedTmEq).

(** ** Reducibility of neutrals at an arbitrary type *)

Module NeNf.

  Record RedTmEq {term : Set} `{ta : tag} `{!Typing term ta}
    `{!ConvNeuConv term ta} {Γ : list term} {A k l : term} : Set :=
    {
      tyL : [Γ |- k : A] ;
      tyR : [Γ |- l : A] ;
      conv : [Γ |- k ~ l : A]
    }.

  Arguments RedTmEq {_ _ _ _}.

  Definition conv_ {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {whne : term -> Type} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!TypingBaseProperties (term := term)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne)}
    {Γ : list term} {t u A B : term} :
    [Γ |- A ≅ B] -> RedTmEq Γ A t u -> RedTmEq Γ B t u.
  Proof.
    intros ? []; econstructor.
    1,2: now eapply ty_conv.
    now eapply convneu_conv.
  Qed.

End NeNf.
