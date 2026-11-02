(** The properties a typing instance of D3 must have for the
    logical relation, first part: context and type formation, typing,
    and conversion of types and terms.
    The properties of well-formed contexts, and those of type
    formation, typing and type and term conversion that mention no term
    constructor, are generic over the terms and come from
    LibLogRel.GenericProperties, LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties and
    LibLogRel.ConvTermBaseProperties, and those of type formation and
    type conversion at Π, Σ and identity types from
    LibLogRel.SigIdTypeProperties, which this file re-exports.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d. The properties of the
    universes, codes and decodings, which replace those of LogRel-Coq's
    universe à la Russell, are written here.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: LibLogRel.GenericProperties,
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.ConvTermBaseProperties, LibLogRel.SigIdTypeProperties,
    MLTTUniverses.GenericTyping,
    MLTTUniverses.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping.
From Loquat.LibLogRel Require Export GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties SigIdTypeProperties.

(** The properties of type formation, typing and type and term
    conversion that mention no term constructor are generic over the
    terms and come from LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties and
    LibLogRel.ConvTermBaseProperties; the classes are named here for
    this system's terms. *)

Notation WfTypeBaseProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.WfTypeBaseProperties
    (term := term) (ta := ta)).
Notation TypingBaseProperties ta :=
  (Loquat.LibLogRel.TypingBaseProperties.TypingBaseProperties
    (term := term) (ta := ta)).
Notation ConvTypeBaseProperties ta :=
  (Loquat.LibLogRel.ConvTypeBaseProperties.ConvTypeBaseProperties
    (term := term) (ta := ta)).
(** The properties of type formation and type conversion at Π, Σ and
    identity types are those of the systems with one universe and come
    from LibLogRel.SigIdTypeProperties; this file's classes
    WfTypeLevelProperties and ConvTypeLevelProperties keep the
    universes, decodings and the types formed by a rule of their own. *)

Notation WfTypeProperties ta :=
  (Loquat.LibLogRel.SigIdTypeProperties.WfTypeProperties
    (term := term) (ta := ta)).
Notation ConvTypeProperties ta :=
  (Loquat.LibLogRel.SigIdTypeProperties.ConvTypeProperties
    (term := term) (ta := ta)).
Notation ConvTermBaseProperties ta :=
  (Loquat.LibLogRel.ConvTermBaseProperties.ConvTermBaseProperties
    (term := term) (ta := ta)).

(** ** Properties of the abstract interface *)

Section GenericTyping.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class WfTypeLevelProperties :=
  {
    wft_U {Γ l} :
      [ |- Γ ] ->
      [ Γ |- U l ] ;
    wft_nat {Γ} :
      [ |- Γ ] ->
      [ Γ |- tNat ] ;
    wft_empty {Γ} :
      [ |- Γ ] ->
      [ Γ |- tEmpty ] ;
    wft_el {Γ} {l a} :
      [ Γ |- a : U l ] ->
      [ Γ |- tEl a ] ;
  }.

  Class TypingProperties :=
  {
    ty_var {Γ} {n decl} :
      [   |- Γ ] ->
      in_ctx Γ n decl ->
      [ Γ |- tRel n : decl ] ;
    ty_lam {Γ}  {A B t} :
        [ Γ |- A ] ->
        [ Γ ,, A |- t : B ] ->
        [ Γ |- tLambda A t : tProd A B] ;
    ty_app {Γ}  {f a A B} :
        [ Γ |- f : tProd A B ] ->
        [ Γ |- a : A ] ->
        [ Γ |- tApp f a : B[a ..] ] ;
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
    ty_emptyElim {Γ P e} :
      [Γ ,,  tEmpty |- P ] ->
      [Γ |- e : tEmpty] ->
      [Γ |- tEmptyElim P e : P[e..]] ;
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
    ty_cU {Γ l j} :
      [|- Γ] -> j < l ->
      [Γ |- cU l j : U l] ;
    ty_cNat {Γ l} :
      [|- Γ] ->
      [Γ |- cNat l : U l] ;
    ty_cEmpty {Γ l} :
      [|- Γ] ->
      [Γ |- cEmpty l : U l] ;
    ty_cProd {Γ l a b} :
      [Γ |- a : U l] ->
      [Γ ,, tEl a |- b : U l] ->
      [Γ |- cProd a b : U l] ;
    ty_cSig {Γ l a b} :
      [Γ |- a : U l] ->
      [Γ ,, tEl a |- b : U l] ->
      [Γ |- cSig a b : U l] ;
    ty_cId {Γ l a x y} :
      [Γ |- a : U l] ->
      [Γ |- x : tEl a] ->
      [Γ |- y : tEl a] ->
      [Γ |- cId a x y : U l] ;
    ty_cLift {Γ l a} :
      [Γ |- a : U l] ->
      [Γ |- cLift a : U (S l)] ;
  }.

  Class ConvTypeLevelProperties :=
  {
    convty_el {Γ l a a'} : [Γ |- a ≅ a' : U l] -> [Γ |- tEl a ≅ tEl a'] ;
    convty_uni {Γ l} :
      [|- Γ] -> [Γ |- U l ≅ U l] ;
    convty_nat {Γ} :
      [|- Γ] -> [Γ |- tNat ≅ tNat] ;
    convty_empty {Γ} :
      [|- Γ] -> [Γ |- tEmpty ≅ tEmpty] ;
  }.

  Class ConvTermProperties :=
  {
    convtm_convneu {Γ n n' A} :
      isPosType A ->
      [Γ |- n ~ n' : A] -> [Γ |- n ≅ n' : A] ;
    convtm_eta {Γ f g A B} :
      [ Γ |- A ] ->
      [ Γ,, A |- B ] ->
      [ Γ |- f : tProd A B ] ->
      isWfFun Γ A B f ->
      [ Γ |- g : tProd A B ] ->
      isWfFun Γ A B g ->
      [ Γ ,, A |- eta_expand f ≅ eta_expand g : B ] ->
      [ Γ |- f ≅ g : tProd A B ] ;
    convtm_zero {Γ} :
      [|-Γ] -> [Γ |- tZero ≅ tZero : tNat] ;
    convtm_succ {Γ} {n n'} :
        [Γ |- n ≅ n' : tNat] ->
        [Γ |- tSucc n ≅ tSucc n' : tNat] ;
    convtm_eta_sig {Γ p p' A B} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- p : tSig A B] ->
      isWfPair Γ A B p ->
      [Γ |- p' : tSig A B] ->
      isWfPair Γ A B p' ->
      [Γ |- tFst p ≅ tFst p' : A] ->
      [Γ |- tSnd p ≅ tSnd p' : B[(tFst p)..]] ->
      [Γ |- p ≅ p' : tSig A B] ;
    convtm_refl {Γ A A' x x'} :
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- tRefl A x ≅ tRefl A' x' : tId A x x] ;
    convtm_cU {Γ l j} :
      [|- Γ] -> j < l -> [Γ |- cU l j ≅ cU l j : U l] ;
    convtm_cNat {Γ l} :
      [|- Γ] -> [Γ |- cNat l ≅ cNat l : U l] ;
    convtm_cEmpty {Γ l} :
      [|- Γ] -> [Γ |- cEmpty l ≅ cEmpty l : U l] ;
    convtm_cProd {Γ l a a' b b'} :
      [Γ |- a : U l] ->
      [Γ |- a ≅ a' : U l] -> [Γ,, tEl a |- b ≅ b' : U l] ->
      [Γ |- cProd a b ≅ cProd a' b' : U l] ;
    convtm_cSig {Γ l a a' b b'} :
      [Γ |- a : U l] ->
      [Γ |- a ≅ a' : U l] -> [Γ,, tEl a |- b ≅ b' : U l] ->
      [Γ |- cSig a b ≅ cSig a' b' : U l] ;
    convtm_cId {Γ l a a' x x' y y'} :
      [Γ |- a ≅ a' : U l] ->
      [Γ |- x ≅ x' : tEl a] ->
      [Γ |- y ≅ y' : tEl a] ->
      [Γ |- cId a x y ≅ cId a' x' y' : U l] ;
  }.


End GenericTyping.
