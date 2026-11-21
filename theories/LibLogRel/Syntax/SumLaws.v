(** Renaming through the unit type, the booleans and binary sums,
    generic over the terms. Each system with these formers instantiates
    the class, its fields holding by computation on its terms; the
    lemmas after it rename the formers under a well-formed
    weakening, as the systems state it.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming computes through these formers. wk_boolElim and
    wk_sumElim are moved from Syntax/WeakeningLemmas.v of MLTTTarget and
    MLTTTarget_Ind, made generic over the terms.

    System: LibLogRel. Layer: syntax.

    License: MIT. *)

From Loquat.LibLogRel Require Import SumFormers.
From Loquat.LibLogRel.AutoSubst Require Import unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import WellWeakening.

(** The eliminators' binders lift the renaming. *)
Class SumLaws {term : Set} `{Unit : HasUnit term} `{Tt : HasTt term}
  `{Bool : HasBool term} `{BTrue : HasTrue term} `{BFalse : HasFalse term}
  `{BoolElim : HasBoolElim term} `{Sum : HasSum term} `{Inl : HasInl term}
  `{Inr : HasInr term} `{SumElim : HasSumElim term}
  `{RenT : Ren1 (nat -> nat) term term} := {
  Unit_ren (ρ : nat -> nat) : (Unit : term)⟨ρ⟩ = (Unit : term) ;
  Tt_ren (ρ : nat -> nat) : (Tt : term)⟨ρ⟩ = (Tt : term) ;
  Bool_ren (ρ : nat -> nat) : (Bool : term)⟨ρ⟩ = (Bool : term) ;
  True_ren (ρ : nat -> nat) : (BTrue : term)⟨ρ⟩ = (BTrue : term) ;
  False_ren (ρ : nat -> nat) : (BFalse : term)⟨ρ⟩ = (BFalse : term) ;
  BoolElim_ren P ht hf b (ρ : nat -> nat) :
    (BoolElim P ht hf b)⟨ρ⟩ = BoolElim P⟨up_ren ρ⟩ ht⟨ρ⟩ hf⟨ρ⟩ b⟨ρ⟩ ;
  Sum_ren A B (ρ : nat -> nat) : (Sum A B)⟨ρ⟩ = Sum A⟨ρ⟩ B⟨ρ⟩ ;
  Inl_ren A B a (ρ : nat -> nat) : (Inl A B a)⟨ρ⟩ = Inl A⟨ρ⟩ B⟨ρ⟩ a⟨ρ⟩ ;
  Inr_ren A B b (ρ : nat -> nat) : (Inr A B b)⟨ρ⟩ = Inr A⟨ρ⟩ B⟨ρ⟩ b⟨ρ⟩ ;
  SumElim_ren A B P hl hr s (ρ : nat -> nat) :
    (SumElim A B P hl hr s)⟨ρ⟩ =
    SumElim A⟨ρ⟩ B⟨ρ⟩ P⟨up_ren ρ⟩ hl⟨up_ren ρ⟩ hr⟨up_ren ρ⟩ s⟨ρ⟩ }.

Section SumLaws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  `{Unit : HasUnit term} `{Tt : HasTt term} `{Bool : HasBool term}
  `{BTrue : HasTrue term} `{BFalse : HasFalse term}
  `{BoolElim : HasBoolElim term} `{Sum : HasSum term} `{Inl : HasInl term}
  `{Inr : HasInr term} `{SumElim : HasSumElim term}
  {SuLaws : SumLaws (Unit := Unit) (Tt := Tt) (Bool := Bool) (BTrue := BTrue)
    (BFalse := BFalse) (BoolElim := BoolElim) (Sum := Sum) (Inl := Inl)
    (Inr := Inr) (SumElim := SumElim)}.

(** ** The formers under a well-formed weakening *)

Lemma wk_unit {Δ Γ : list term} (ρ : Δ ≤ Γ) : (Unit : term)⟨ρ⟩ = (Unit : term).
Proof. exact (Unit_ren _). Qed.

Lemma wk_bool {Δ Γ : list term} (ρ : Δ ≤ Γ) : (Bool : term)⟨ρ⟩ = (Bool : term).
Proof. exact (Bool_ren _). Qed.

Lemma wk_true {Δ Γ : list term} (ρ : Δ ≤ Γ) : (BTrue : term)⟨ρ⟩ = (BTrue : term).
Proof. exact (True_ren _). Qed.

Lemma wk_false {Δ Γ : list term} (ρ : Δ ≤ Γ) : (BFalse : term)⟨ρ⟩ = (BFalse : term).
Proof. exact (False_ren _). Qed.

Lemma wk_sum {A B : term} {Δ Γ : list term} (ρ : Δ ≤ Γ) :
  (Sum A B)⟨ρ⟩ = Sum A⟨ρ⟩ B⟨ρ⟩.
Proof. exact (Sum_ren _ _ _). Qed.

Lemma wk_inl {A B a : term} {Δ Γ : list term} (ρ : Δ ≤ Γ) :
  (Inl A B a)⟨ρ⟩ = Inl A⟨ρ⟩ B⟨ρ⟩ a⟨ρ⟩.
Proof. exact (Inl_ren _ _ _ _). Qed.

Lemma wk_inr {A B b : term} {Δ Γ : list term} (ρ : Δ ≤ Γ) :
  (Inr A B b)⟨ρ⟩ = Inr A⟨ρ⟩ B⟨ρ⟩ b⟨ρ⟩.
Proof. exact (Inr_ren _ _ _ _). Qed.

(** The eliminators, as the systems state them. *)

Lemma wk_boolElim {P ht hf b : term} {Δ Γ : list term} (ρ : Δ ≤ Γ) :
  BoolElim P⟨wk_up (Bool : term) ρ⟩ ht⟨ρ⟩ hf⟨ρ⟩ b⟨ρ⟩ = (BoolElim P ht hf b)⟨ρ⟩.
Proof. symmetry; exact (BoolElim_ren _ _ _ _ _). Qed.

Lemma wk_sumElim {A B P hl hr s : term} {Δ Γ : list term} (ρ : Δ ≤ Γ) :
  SumElim A⟨ρ⟩ B⟨ρ⟩ P⟨wk_up (Sum A B) ρ⟩ hl⟨wk_up A ρ⟩ hr⟨wk_up B ρ⟩ s⟨ρ⟩
  = (SumElim A B P hl hr s)⟨ρ⟩.
Proof. symmetry; exact (SumElim_ren _ _ _ _ _ _ _). Qed.

End SumLaws.
