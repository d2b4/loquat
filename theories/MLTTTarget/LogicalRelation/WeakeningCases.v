(** The cases of D5's logical relation under a well-formed weakening,
    but for Π, Σ, unit, booleans and sums: the reducibility data of
    universes, neutral types, natural numbers, the empty type and
    identity types, and their term relations, weakened. They are generic over the terms and come from
    LibLogRel.LogRelWeakeningCasesProp, which this file re-exports; the
    renaming laws of D5's formers, of its test for a code and of its
    test for a lift, which those cases take as classes, are the
    instances below, by computation on D5's terms.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d: wkU,
    wkURedTerm, the weakening of neutral types and of natural numbers,
    and wkIdRedTy with the weakening of its terms, here over term
    relations in place of reducibility packs.

    The file is D3's MLTTUniverses.LogicalRelation.WeakeningCases,
    unchanged but for its imports, which give D5's terms.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelWeakeningCasesProp.

#[export] Instance ClosedRen_tNat : ClosedRen tNat := fun _ => eq_refl.
#[export] Instance ClosedRen_tZero : ClosedRen tZero := fun _ => eq_refl.
#[export] Instance ClosedRen_tEmpty : ClosedRen tEmpty := fun _ => eq_refl.
#[export] Instance UnaryRen_tSucc : UnaryRen tSucc := fun _ _ => eq_refl.
#[export] Instance UnaryRen_tEl : UnaryRen tEl := fun _ _ => eq_refl.
#[export] Instance BinaryRen_tRefl : BinaryRen tRefl := fun _ _ _ => eq_refl.
#[export] Instance TernaryRen_tId : TernaryRen tId := fun _ _ _ _ => eq_refl.
#[export] Instance CodeRen_isCode : CodeRen isCode.
Proof. intros a ρ code; apply isCode_ren; exact code. Defined. (* data: a code in Set *)
#[export] Instance LiftTestRen_isLift : LiftTestRen isLift :=
  fun t ρ => isLift_ren ρ t.
