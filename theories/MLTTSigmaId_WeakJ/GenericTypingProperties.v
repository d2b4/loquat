(** The properties a typing instance of D2-W must have for the
    logical relation, first part: context and type formation, typing,
    and conversion of types and terms.
    The properties of well-formed contexts, and those of type
    formation, typing and type and term conversion that mention no term
    constructor but the universe, are generic over the terms and come
    from LibLogRel.GenericProperties, LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties and
    LibLogRel.ConvTermBaseProperties, the classes of type formation
    and type conversion at Π, Σ and identity types come from
    LibLogRel.SigIdTypeProperties, the class of typing comes from
    LibLogRel.SigIdTypingProperties, and the class of term conversion
    comes from LibLogRel.SigIdConvTermProperties; this file re-exports
    them all and names the classes for its terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d. The typing field of
    tIdElimComp is written here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.GenericProperties,
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.ConvTermBaseProperties, LibLogRel.SigIdTypeProperties,
    LibLogRel.SigIdConvTermProperties, LibLogRel.SigIdTypingProperties,
    MLTTSigmaId_WeakJ.GenericTyping, MLTTSigmaId_WeakJ.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericTyping.
From Loquat.LibLogRel Require Export GenericProperties
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  SigIdTypeProperties SigIdConvTermProperties SigIdTypingProperties.

(** The properties of type formation, typing and type and term
    conversion that mention no term constructor but the universe are
    generic over the terms and come from LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties and
    LibLogRel.ConvTermBaseProperties; the classes are named here for
    this system's terms and universe. *)

Notation WfTypeBaseProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.WfTypeBaseProperties
    (term := term) (ta := ta)).
Notation WfTypeUnivProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.WfTypeUnivProperties
    (term := term) (U := U) (ta := ta)).
Notation TypingBaseProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.TypingBaseProperties
    (term := term) (ta := ta)).

Notation ConvTypeBaseProperties ta :=
  (Loquat.LibLogRel.ConvTypeBaseProperties.ConvTypeBaseProperties
    (term := term) (ta := ta)).
Notation ConvTypeUnivProperties ta :=
  (Loquat.LibLogRel.ConvTypeBaseProperties.ConvTypeUnivProperties
    (term := term) (U := U) (ta := ta)).
(** The properties of type formation and type conversion at Π, Σ and
    identity types, and of term conversion, are generic over the terms
    and come from LibLogRel.SigIdTypeProperties and
    LibLogRel.SigIdConvTermProperties; the classes are named here for
    this system's terms. *)

Notation WfTypeProperties ta :=
  (Loquat.LibLogRel.SigIdTypeProperties.WfTypeProperties
    (term := term) (ta := ta)).
Notation ConvTypeProperties ta :=
  (Loquat.LibLogRel.SigIdTypeProperties.ConvTypeProperties
    (term := term) (ta := ta)).

Notation ConvTermBaseProperties ta :=
  (Loquat.LibLogRel.ConvTermBaseProperties.ConvTermBaseProperties
    (term := term) (ta := ta)).
Notation ConvTermProperties ta :=
  (Loquat.LibLogRel.SigIdConvTermProperties.ConvTermProperties
    (term := term) (isPosType := isPosType) (ta := ta)).
Notation ConvTermUnivProperties ta :=
  (Loquat.LibLogRel.SigIdConvTermProperties.ConvTermUnivProperties
    (term := term) (U := U) (ta := ta)).

(** The properties of typing that mention term constructors are generic
    over the terms and come from LibLogRel.SigIdTypingProperties, those
    at the universe in a class of their own; the classes are named here
    for this system's terms. *)

Notation TypingProperties ta :=
  (Loquat.LibLogRel.SigIdTypingProperties.TypingProperties
    (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)).
Notation TypingUnivProperties ta :=
  (Loquat.LibLogRel.SigIdTypingProperties.TypingUnivProperties
    (term := term) (U := U) (ta := ta)).

(** ** Properties of the abstract interface

    The typing rule of tIdElimComp, the one property of typing that D2
    does not have, is a class of its own. *)

Section GenericTyping.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class TypingIdElimCompProperties :=
  {
    ty_IdElimComp {Γ A x P hr} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr : P[tRefl A x .: x..]] ->
      [Γ |- tIdElimComp A x P hr :
        tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr];
  }.

End GenericTyping.
