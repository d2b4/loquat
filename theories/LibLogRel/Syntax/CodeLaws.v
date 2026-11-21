(** Renaming through the codes of Π, Σ and identity types, generic over
    the terms. Each system whose universes are a hierarchy of codes
    instantiates the class, its fields holding by computation on its
    terms; the lemmas after it rename the codes under a well-formed
    weakening, as the systems state it.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the laws are the equations by which AutoSubst's
    generated renaming computes through these formers. wk_cprod and
    wk_csig are moved from Syntax/WeakeningLemmas.v of MLTTUniverses,
    MLTTTarget and MLTTTarget_Ind, made generic over the terms.

    System: LibLogRel. Layer: syntax.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers LevelFormers.
From Loquat.LibLogRel.AutoSubst Require Import unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import WellWeakening.

(** A code's binder lifts the renaming. *)
Class CodeLaws {term : Set} `{CProd : HasCProd term} `{CSig : HasCSig term}
  `{CId : HasCId term} `{RenT : Ren1 (nat -> nat) term term} := {
  CProd_ren a b (ρ : nat -> nat) : (CProd a b)⟨ρ⟩ = CProd a⟨ρ⟩ b⟨up_ren ρ⟩ ;
  CSig_ren a b (ρ : nat -> nat) : (CSig a b)⟨ρ⟩ = CSig a⟨ρ⟩ b⟨up_ren ρ⟩ ;
  CId_ren a x y (ρ : nat -> nat) : (CId a x y)⟨ρ⟩ = CId a⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ }.

Section CodeLaws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  `{El : HasEl term} `{CProd : HasCProd term} `{CSig : HasCSig term}
  `{CId : HasCId term}
  {CLaws : CodeLaws (CProd := CProd) (CSig := CSig) (CId := CId)}.

(** ** The codes under a well-formed weakening, as the systems state
    them *)

Lemma wk_cprod {a b : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  CProd a⟨ρ⟩ b⟨wk_up (El a) ρ⟩ = (CProd a b)⟨ρ⟩.
Proof. symmetry; exact (CProd_ren _ _ _). Qed.

Lemma wk_csig {a b : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  CSig a⟨ρ⟩ b⟨wk_up (El a) ρ⟩ = (CSig a b)⟨ρ⟩.
Proof. symmetry; exact (CSig_ren _ _ _). Qed.

Lemma wk_cid {a x y : term} {Γ Δ : list term} (ρ : Δ ≤ Γ) :
  CId a⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ = (CId a x y)⟨ρ⟩.
Proof. symmetry; exact (CId_ren _ _ _ _). Qed.

End CodeLaws.
