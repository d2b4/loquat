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
    LibLogRel.SigIdTypeProperties, and the class of term conversion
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
    LibLogRel.SigIdConvTermProperties,
    MLTTSigmaId_WeakJ.GenericTyping, MLTTSigmaId_WeakJ.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericTyping.
From Loquat.LibLogRel Require Export GenericProperties
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  SigIdTypeProperties SigIdConvTermProperties.

(** The properties of type formation, typing and type and term
    conversion that mention no term constructor but the universe are
    generic over the terms and come from LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties and
    LibLogRel.ConvTermBaseProperties; the classes are named here for
    this system's terms and universe. *)

Notation WfTypeBaseProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.WfTypeBaseProperties
    (term := term) (U := U) (ta := ta)).
Notation TypingBaseProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.TypingBaseProperties
    (term := term) (ta := ta)).

Notation ConvTypeBaseProperties ta :=
  (Loquat.LibLogRel.ConvTypeBaseProperties.ConvTypeBaseProperties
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

(** ** Properties of the abstract interface *)

Section GenericTyping.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class TypingProperties :=
  {
    ty_var {Γ} {n decl} :
      [   |- Γ ] ->
      in_ctx Γ n decl ->
      [ Γ |- tRel n : decl ] ;
    ty_prod {Γ} {A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        [ Γ |- tProd A B : U ] ;
    ty_lam {Γ}  {A B t} :
        [ Γ |- A ] ->
        [ Γ ,, A |- t : B ] ->
        [ Γ |- tLambda A t : tProd A B] ;
    ty_app {Γ}  {f a A B} :
        [ Γ |- f : tProd A B ] ->
        [ Γ |- a : A ] ->
        [ Γ |- tApp f a : B[a ..] ] ;
    ty_nat {Γ} :
        [|-Γ] ->
        [Γ |- tNat : U] ;
    ty_zero {Γ} :
        [|-Γ] ->
        [Γ |- tZero : tNat] ;
    ty_succ {Γ n} :
        [Γ |- n : tNat] ->
        [Γ |- tSucc n : tNat] ;
    ty_natElim {Γ P hz hs n} :
      [Γ ,, tNat |- P ] ->
      [Γ |- hz : P[tZero..]] ->
      [Γ |- hs : elimSuccHypTy P] ->
      [Γ |- n : tNat] ->
      [Γ |- tNatElim P hz hs n : P[n..]] ;
    ty_empty {Γ} :
        [|-Γ] ->
        [Γ |- tEmpty : U] ;
    ty_emptyElim {Γ P e} :
      [Γ ,,  tEmpty |- P ] ->
      [Γ |- e : tEmpty] ->
      [Γ |- tEmptyElim P e : P[e..]] ;
    ty_sig {Γ} {A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        [ Γ |- tSig A B : U ] ;
    ty_pair {Γ} {A B a b} :
        [ Γ |- A ] ->
        [Γ ,, A |- B ] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        [Γ |- tPair A B a b : tSig A B] ;
    ty_fst {Γ A B p} :
        [Γ |- p : tSig A B] ->
        [Γ |- tFst p : A] ;
    ty_snd {Γ A B p} :
        [Γ |- p : tSig A B] ->
        [Γ |- tSnd p : B[(tFst p)..]] ;
    ty_Id {Γ} {A x y} :
      [Γ |- A : U] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- tId A x y : U] ;
    ty_refl {Γ A x} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- tRefl A x : tId A x x] ;
    ty_IdElim {Γ A x P hr y e} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr : P[tRefl A x .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- e : tId A x y] ->
      [Γ |- tIdElim A x P hr y e : P[e .: y..]];
    ty_IdElimComp {Γ A x P hr} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr : P[tRefl A x .: x..]] ->
      [Γ |- tIdElimComp A x P hr :
        tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr];
  }.



End GenericTyping.
