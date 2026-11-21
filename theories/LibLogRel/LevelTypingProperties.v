(** The properties of type formation, typing and type and term
    conversion that the logical relation asks of a typing instance of
    a system whose universes are a hierarchy of codes à la Tarski,
    generic over the terms: the formation of the universes, the
    natural numbers, the empty type and the decodings; the typing of
    the codes and of their lifts; their conversions. D3, D5 and D5-Ind
    name them for their terms in their GenericTypingProperties.v, and
    D5 and D5-Ind add the classes of their unit, booleans and sums.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d, through D3's
    GenericTypingProperties.v, whose classes WfTypeLevelProperties,
    TypingLevelProperties, ConvTypeLevelProperties and
    ConvTermLevelProperties these are, with the terms made a parameter
    and the formers found by instance resolution (LibLogRel.TermFormers,
    LibLogRel.LevelFormers). The universes, codes and decodings, which
    replace LogRel-Coq's universe à la Russell, were written in D3.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers LevelFormers JudgmentNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section LevelTypingProperties.

  Context {term : Set}
    `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
    `{Nat : HasNat term} `{Empty : HasEmpty term}
    `{CU : HasCU term} `{CNat : HasCNat term} `{CEmpty : HasCEmpty term}
    `{CProd : HasCProd term} `{CSig : HasCSig term} `{CId : HasCId term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}.

  Class WfTypeLevelProperties :=
  {
    wft_U {Γ : list term} {l} :
      [ |- Γ ] ->
      [ Γ |- Sort l ] ;
    wft_nat {Γ : list term} :
      [ |- Γ ] ->
      [ Γ |- (Nat : term) ] ;
    wft_empty {Γ : list term} :
      [ |- Γ ] ->
      [ Γ |- (Empty : term) ] ;
    wft_el {Γ : list term} {l a} :
      [ Γ |- a : Sort l ] ->
      [ Γ |- El a ] ;
  }.

  Class TypingLevelProperties :=
  {
    ty_cU {Γ : list term} {l j} :
      [|- Γ] -> j < l ->
      [Γ |- CU l j : Sort l] ;
    ty_cNat {Γ : list term} {l} :
      [|- Γ] ->
      [Γ |- CNat l : Sort l] ;
    ty_cEmpty {Γ : list term} {l} :
      [|- Γ] ->
      [Γ |- CEmpty l : Sort l] ;
    ty_cProd {Γ : list term} {l a b} :
      [Γ |- a : Sort l] ->
      [Γ ,, El a |- b : Sort l] ->
      [Γ |- CProd a b : Sort l] ;
    ty_cSig {Γ : list term} {l a b} :
      [Γ |- a : Sort l] ->
      [Γ ,, El a |- b : Sort l] ->
      [Γ |- CSig a b : Sort l] ;
    ty_cId {Γ : list term} {l a x y} :
      [Γ |- a : Sort l] ->
      [Γ |- x : El a] ->
      [Γ |- y : El a] ->
      [Γ |- CId a x y : Sort l] ;
    ty_cLift {Γ : list term} {l a} :
      [Γ |- a : Sort l] ->
      [Γ |- Lift a : Sort (S l)] ;
  }.

  Class ConvTypeLevelProperties :=
  {
    convty_el {Γ : list term} {l a a'} :
      [Γ |- a ≅ a' : Sort l] -> [Γ |- El a ≅ El a'] ;
    convty_uni {Γ : list term} {l} :
      [|- Γ] -> [Γ |- Sort l ≅ Sort l] ;
    convty_nat {Γ : list term} :
      [|- Γ] -> [Γ |- (Nat : term) ≅ (Nat : term)] ;
    convty_empty {Γ : list term} :
      [|- Γ] -> [Γ |- (Empty : term) ≅ (Empty : term)] ;
  }.

  Class ConvTermLevelProperties :=
  {
    convtm_cU {Γ : list term} {l j} :
      [|- Γ] -> j < l -> [Γ |- CU l j ≅ CU l j : Sort l] ;
    convtm_cNat {Γ : list term} {l} :
      [|- Γ] -> [Γ |- CNat l ≅ CNat l : Sort l] ;
    convtm_cEmpty {Γ : list term} {l} :
      [|- Γ] -> [Γ |- CEmpty l ≅ CEmpty l : Sort l] ;
    convtm_cProd {Γ : list term} {l a a' b b'} :
      [Γ |- a : Sort l] ->
      [Γ |- a ≅ a' : Sort l] -> [Γ,, El a |- b ≅ b' : Sort l] ->
      [Γ |- CProd a b ≅ CProd a' b' : Sort l] ;
    convtm_cSig {Γ : list term} {l a a' b b'} :
      [Γ |- a : Sort l] ->
      [Γ |- a ≅ a' : Sort l] -> [Γ,, El a |- b ≅ b' : Sort l] ->
      [Γ |- CSig a b ≅ CSig a' b' : Sort l] ;
    convtm_cId {Γ : list term} {l a a' x x' y y'} :
      [Γ |- a ≅ a' : Sort l] ->
      [Γ |- x ≅ x' : El a] ->
      [Γ |- y ≅ y' : El a] ->
      [Γ |- CId a x y ≅ CId a' x' y' : Sort l] ;
  }.

End LevelTypingProperties.
