(** Validity of the rules for identity types: the type former and its
    congruence, at a type level and in the universe, refl, and the
    lemmas on the motive of J.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d, up to
    idElimMotiveScons2Red; the rest of that file is in
    MLTTSigmaId_WeakJ.Validity.Introductions.IdElim. The validity lemmas are
    generic over the terms and come from LibLogRel.ValidityIntroId,
    which this file re-exports; IdValidU and reflValid, headline
    theorems, are restated here and proved by the library's. The
    equations between substitutions that IdElim uses stay here, proved
    by AutoSubst.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe.
From Loquat.LibLogRel Require Export ValidityIntroId.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma IdValidU `{GenericTypingProperties} {Γ Γ' l A A' x x' y y'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VU := UValid VΓ)
    (VAU : [_ ||-v<one> A ≅ A' : U | VΓ | VU])
    (VA := univValid l VAU)
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA]) :
    [_ ||-v<one> tId A x y ≅ tId A' x' y' : _ | VΓ | VU].
Proof. exact (ValidityIntroId.IdValidU VΓ VAU Vx Vy). Qed.

Lemma reflValid `{GenericTypingProperties} {Γ Γ' l A A' B x x'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VId : [_ ||-v<l> tId A x x ≅ B | VΓ]) :
    [_ ||-v<l> tRefl A x ≅ tRefl A' x' : _ | _ | VId].
Proof. exact (ValidityIntroId.reflValid VΓ VA Vx VId). Qed.

Lemma subst_upup_scons2 (P e y : term) (σ : nat -> term) : P[up_term_term (up_term_term σ)][e .: y..] = P [e .: (y .: σ)].
Proof. now asimpl. Qed.

Lemma up_twice_subst t a b σ :
  t[up_term_term (up_term_term σ)][a[σ] .: b[σ]..] =
  t[a .: b..][σ].
Proof. now bsimpl. Qed.

Lemma idElimMotive_Idsubst_eq {Γ Δ A x σ} :
  tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0) = (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0))[up_term_term σ].
Proof. now bsimpl. Qed.
