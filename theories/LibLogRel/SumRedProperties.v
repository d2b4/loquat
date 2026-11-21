(** The properties of neutral conversion and typed reduction at the
    unit type, the booleans and binary sums that the logical relation
    asks of a typing instance, generic over the terms: the neutral
    conversion of the eliminators of booleans and sums, the reduction of
    the decodings of their codes, the reductions of those eliminators,
    and the reductions of the lifts of their codes. D5 and D5-Ind name
    them for their terms in their GenericTypingBundle.v.

    Source: Written here, following D5's GenericTypingBundle.v, whose
    classes ConvNeuLevelProperties, RedTypeElProperties and
    RedTermLevelProperties held these fields beside those of
    LibLogRel.LevelRedProperties, written there in the form of
    LogRel-Coq's classes (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024, file theories/GenericTyping.v
    at commit 9ca549d); here with the terms made a parameter and the
    formers found by instance resolution (LibLogRel.TermFormers,
    LibLogRel.SumFormers).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers SumFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SumRedProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{Rel : HasRel term} `{Sort : HasSort term} `{El : HasEl term}
    `{Lift : HasLift term}
    `{Unit : HasUnit term} `{Bool : HasBool term}
    `{BTrue : HasTrue term} `{BFalse : HasFalse term}
    `{BoolElim : HasBoolElim term} `{Sum : HasSum term}
    `{Inl : HasInl term} `{Inr : HasInr term} `{SumElim : HasSumElim term}
    `{CUnit : HasCUnit term} `{CBool : HasCBool term} `{CSum : HasCSum term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class ConvNeuSumProperties :=
  {
    convneu_boolElim {Γ : list term} {P P' ht ht' hf hf' b b'} :
        [Γ ,, (Bool : term) |- P ≅ P'] ->
        [Γ |- ht ≅ ht' : P[(BTrue : term)..]] ->
        [Γ |- hf ≅ hf' : P[(BFalse : term)..]] ->
        [Γ |- b ~ b' : (Bool : term)] ->
        [Γ |- BoolElim P ht hf b ~ BoolElim P' ht' hf' b' : P[b..]] ;
    convneu_sumElim {Γ : list term} {A A' B B' P P' hl hl' hr hr' s s'} :
      (* Parameters well formed: required by declarative instance *)
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ ,, Sum A B |- P ≅ P'] ->
      [Γ ,, A |- hl ≅ hl' : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr ≅ hr' : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- s ~ s' : Sum A B] ->
      [Γ |- SumElim A B P hl hr s ~ SumElim A' B' P' hl' hr' s' : P[s..]] ;
  }.

  Class RedTypeElSumProperties :=
  {
    redty_elUnit {Γ : list term} {l} :
      [|- Γ] -> [Γ |- El (CUnit l) ⤳* Unit] ;
    redty_elBool {Γ : list term} {l} :
      [|- Γ] -> [Γ |- El (CBool l) ⤳* Bool] ;
    redty_elSum {Γ : list term} {l a b} :
      [Γ |- a : Sort l] -> [Γ |- b : Sort l] ->
      [Γ |- El (CSum a b) ⤳* Sum (El a) (El b)] ;
  }.

  Class RedTermSumProperties :=
  {
    redtm_boolElimTrue {Γ : list term} {P ht hf} :
      [Γ ,, (Bool : term) |- P ] ->
      [Γ |- ht : P[(BTrue : term)..]] ->
      [Γ |- hf : P[(BFalse : term)..]] ->
      [Γ |- BoolElim P ht hf BTrue ⤳* ht : P[(BTrue : term)..]] ;
    redtm_boolElimFalse {Γ : list term} {P ht hf} :
      [Γ ,, (Bool : term) |- P ] ->
      [Γ |- ht : P[(BTrue : term)..]] ->
      [Γ |- hf : P[(BFalse : term)..]] ->
      [Γ |- BoolElim P ht hf BFalse ⤳* hf : P[(BFalse : term)..]] ;
    redtm_boolElim {Γ : list term} {P ht hf b b'} :
      [Γ ,, (Bool : term) |- P ] ->
      [Γ |- ht : P[(BTrue : term)..]] ->
      [Γ |- hf : P[(BFalse : term)..]] ->
      [Γ |- b ⤳* b' : (Bool : term)] ->
      [Γ |- BoolElim P ht hf b ⤳* BoolElim P ht hf b' : P[b..]] ;
    redtm_sumElimInl {Γ : list term} {A B P hl hr A' B' a} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, Sum A B |- P] ->
      [Γ ,, A |- hl : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- A'] ->
      [Γ |- B'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ |- a : A] ->
      [Γ |- SumElim A B P hl hr (Inl A' B' a) ⤳* hl[a..] : P[(Inl A' B' a)..]] ;
    redtm_sumElimInr {Γ : list term} {A B P hl hr A' B' b} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, Sum A B |- P] ->
      [Γ ,, A |- hl : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- A'] ->
      [Γ |- B'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ |- b : B] ->
      [Γ |- SumElim A B P hl hr (Inr A' B' b) ⤳* hr[b..] : P[(Inr A' B' b)..]] ;
    redtm_sumElim {Γ : list term} {A B P hl hr s s'} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, Sum A B |- P] ->
      [Γ ,, A |- hl : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- s ⤳* s' : Sum A B] ->
      [Γ |- SumElim A B P hl hr s ⤳* SumElim A B P hl hr s' : P[s..]] ;
    redtm_liftUnit {Γ : list term} {l} :
      [|- Γ] ->
      [Γ |- Lift (CUnit l) ⤳* CUnit (S l) : Sort (S l)] ;
    redtm_liftBool {Γ : list term} {l} :
      [|- Γ] ->
      [Γ |- Lift (CBool l) ⤳* CBool (S l) : Sort (S l)] ;
    redtm_liftSum {Γ : list term} {l a b} :
      [Γ |- a : Sort l] -> [Γ |- b : Sort l] ->
      [Γ |- Lift (CSum a b) ⤳* CSum (Lift a) (Lift b) : Sort (S l)] ;
  }.

End SumRedProperties.
