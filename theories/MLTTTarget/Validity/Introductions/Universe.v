(** Validity of D5's universes: in a valid context, the universe [U j]
    is a valid type at every level above [j]; the decodings of valid
    codes are valid types at the level of their universe; the lift of
    valid codes is valid, and its decoding valid-convertible to that of
    the code.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Universe.v at commit 9ca549d, its
    UValid and univValid, for each universe of D5's hierarchy; the
    lifts are written here.

    The file is D3's MLTTUniverses.Validity.Introductions.Universe,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Lift,
    MLTTTarget.Validity.Validity, .Properties.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Lift.
From Loquat.MLTTTarget.Validity Require Import Validity Properties.

Section Universe.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_U {l Γ j} : [||-v Γ] -> j < l -> [Γ ||-v<l> U j].
  Proof.
    intros [S h] hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ]; exact (RedTyEq_U wfΔ hj).
  Qed.

  (** The decodings of valid codes. *)
  Theorem VTyEq_El {l Γ j a a'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<j> tEl a ≅ tEl a'].
  Proof.
    intros [S [h ha]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (RedTmEq_U_El (proj2 (ha _ _ _ hσ))).
  Qed.

  (** Lifts. *)
  Theorem VTmEq_cLift {l l' Γ j a a'} :
    S j < l' -> [Γ ||-v<l> a ≅ a' : U j] ->
    [Γ ||-v<l'> cLift a ≅ cLift a' : U (S j)].
  Proof.
    intros hj [S [h ha]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ]; split; [exact (RedTyEq_U wfΔ hj)|].
    exact (RedTmEq_cLift hj (proj2 (ha _ _ _ hσ))).
  Qed.

  Theorem VTyEq_El_lift {l Γ j a a'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<j> tEl (cLift a) ≅ tEl a'].
  Proof.
    intros [S [h ha]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (RedTyEq_El_lift (proj2 (ha _ _ _ hσ))).
  Qed.

End Universe.
