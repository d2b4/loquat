(** The properties of type formation, typing and type and term
    conversion at the unit type, the booleans and binary sums that the
    logical relation asks of a typing instance, generic over the terms:
    their formation, the typing of their constructors, eliminators and
    codes, and their conversions. D5 and D5-Ind name them for their
    terms in their GenericTypingProperties.v.

    Source: Written here, following D5's GenericTypingProperties.v,
    whose classes WfTypeSumProperties, TypingSumProperties,
    ConvTypeSumProperties and ConvTermSumProperties these are, written
    there in the form of LogRel-Coq's classes (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024, file
    theories/GenericTyping.v at commit 9ca549d); here with the terms
    made a parameter and the formers found by instance resolution
    (LibLogRel.TermFormers, LibLogRel.SumFormers).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers SumFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SumTypingProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{Rel : HasRel term} `{Sort : HasSort term}
    `{Unit : HasUnit term} `{Tt : HasTt term} `{Bool : HasBool term}
    `{BTrue : HasTrue term} `{BFalse : HasFalse term}
    `{BoolElim : HasBoolElim term} `{Sum : HasSum term}
    `{Inl : HasInl term} `{Inr : HasInr term} `{SumElim : HasSumElim term}
    `{CUnit : HasCUnit term} `{CBool : HasCBool term} `{CSum : HasCSum term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}.

  Class WfTypeSumProperties :=
  {
    wft_unit {Γ : list term} :
      [ |- Γ ] ->
      [ Γ |- (Unit : term) ] ;
    wft_bool {Γ : list term} :
      [ |- Γ ] ->
      [ Γ |- (Bool : term) ] ;
    wft_sum {Γ : list term} {A B} :
      [ Γ |- A ] ->
      [ Γ |- B ] ->
      [ Γ |- Sum A B ] ;
  }.

  Class TypingSumProperties :=
  {
    ty_tt {Γ : list term} :
      [|- Γ] ->
      [Γ |- (Tt : term) : (Unit : term)] ;
    ty_true {Γ : list term} :
      [|- Γ] ->
      [Γ |- (BTrue : term) : (Bool : term)] ;
    ty_false {Γ : list term} :
      [|- Γ] ->
      [Γ |- (BFalse : term) : (Bool : term)] ;
    ty_boolElim {Γ : list term} {P ht hf b} :
      [Γ ,, (Bool : term) |- P ] ->
      [Γ |- ht : P[(BTrue : term)..]] ->
      [Γ |- hf : P[(BFalse : term)..]] ->
      [Γ |- b : (Bool : term)] ->
      [Γ |- BoolElim P ht hf b : P[b..]] ;
    ty_inl {Γ : list term} {A B a} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- a : A] ->
      [Γ |- Inl A B a : Sum A B] ;
    ty_inr {Γ : list term} {A B b} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- b : B] ->
      [Γ |- Inr A B b : Sum A B] ;
    ty_sumElim {Γ : list term} {A B P hl hr s} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, Sum A B |- P] ->
      [Γ ,, A |- hl : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- s : Sum A B] ->
      [Γ |- SumElim A B P hl hr s : P[s..]] ;
    ty_cUnit {Γ : list term} {l} :
      [|- Γ] ->
      [Γ |- CUnit l : Sort l] ;
    ty_cBool {Γ : list term} {l} :
      [|- Γ] ->
      [Γ |- CBool l : Sort l] ;
    ty_cSum {Γ : list term} {l a b} :
      [Γ |- a : Sort l] ->
      [Γ |- b : Sort l] ->
      [Γ |- CSum a b : Sort l] ;
  }.

  Class ConvTypeSumProperties :=
  {
    convty_unit {Γ : list term} :
      [|- Γ] -> [Γ |- (Unit : term) ≅ (Unit : term)] ;
    convty_bool {Γ : list term} :
      [|- Γ] -> [Γ |- (Bool : term) ≅ (Bool : term)] ;
    convty_sum {Γ : list term} {A A' B B'} :
      [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- Sum A B ≅ Sum A' B'] ;
  }.

  Class ConvTermSumProperties :=
  {
    convtm_eta_unit {Γ : list term} {t t'} :
      [Γ |- t : (Unit : term)] ->
      [Γ |- t' : (Unit : term)] ->
      [Γ |- t ≅ t' : (Unit : term)] ;
    convtm_true {Γ : list term} :
      [|- Γ] -> [Γ |- (BTrue : term) ≅ (BTrue : term) : (Bool : term)] ;
    convtm_false {Γ : list term} :
      [|- Γ] -> [Γ |- (BFalse : term) ≅ (BFalse : term) : (Bool : term)] ;
    convtm_inl {Γ : list term} {A A' B B' a a'} :
      [Γ |- A] -> [Γ |- B] ->
      [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- a ≅ a' : A] ->
      [Γ |- Inl A B a ≅ Inl A' B' a' : Sum A B] ;
    convtm_inr {Γ : list term} {A A' B B' b b'} :
      [Γ |- A] -> [Γ |- B] ->
      [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- b ≅ b' : B] ->
      [Γ |- Inr A B b ≅ Inr A' B' b' : Sum A B] ;
    convtm_cUnit {Γ : list term} {l} :
      [|- Γ] -> [Γ |- CUnit l ≅ CUnit l : Sort l] ;
    convtm_cBool {Γ : list term} {l} :
      [|- Γ] -> [Γ |- CBool l ≅ CBool l : Sort l] ;
    convtm_cSum {Γ : list term} {l a a' b b'} :
      [Γ |- a ≅ a' : Sort l] -> [Γ |- b ≅ b' : Sort l] ->
      [Γ |- CSum a b ≅ CSum a' b' : Sort l] ;
  }.

End SumTypingProperties.
