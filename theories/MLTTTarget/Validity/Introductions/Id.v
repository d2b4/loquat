(** Validity of D5's identity types: the identity type of valid
    endpoints is valid, and so are reflexivity and the code [cId] of a
    valid code and endpoints.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d (IdValid,
    IdValidU, reflValid). The code takes its endpoints at the level of
    its universe, as [RedTmEq_cId] does.

    The file is D3's MLTTUniverses.Validity.Introductions.Id,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Id,
    MLTTTarget.Validity.Validity, .Properties, .Structural.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Id.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural.

Section Id.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_Id {l Γ A A' x x' y y'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] -> [Γ ||-v<l> y ≅ y' : A] ->
    [Γ ||-v<l> tId A x y ≅ tId A' x' y'].
  Proof.
    intros [S [h hA]] hx hy; exists S; split; [exact h|].
    intros Δ σ σ' hσ; cbn.
    exact (RedTyEq_Id (hA _ _ _ hσ) (proj2 (VTmEq_at hx h _ _ _ hσ))
      (proj2 (VTmEq_at hy h _ _ _ hσ))).
  Qed.

  Theorem VTmEq_refl {l Γ A A' x x'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] ->
    [Γ ||-v<l> tRefl A x ≅ tRefl A' x' : tId A x x].
  Proof.
    intros hA hx.
    pose proof (VTmEq_trans hx (VTmEq_sym hx)) as hxx.
    pose proof (VTyEq_Id (VTyEq_refl_l hA) hxx hxx) as hId.
    destruct hA as [S [h hA]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VTyEq_at hId h _ _ _ hσ)|]; cbn.
    exact (RedTmEq_refl (hA _ _ _ hσ) (proj2 (VTmEq_at hx h _ _ _ hσ))).
  Qed.

  (** The code of identity types. *)
  Theorem VTmEq_cId {l Γ j a a' x x' y y'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<j> x ≅ x' : tEl a] ->
    [Γ ||-v<j> y ≅ y' : tEl a] -> j < l ->
    [Γ ||-v<l> cId a x y ≅ cId a' x' y' : U j].
  Proof.
    intros [S [h ha]] hx hy hj; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ]; cbn.
    split; [exact (RedTyEq_U wfΔ hj)|].
    exact (RedTmEq_cId hj (proj2 (ha _ _ _ hσ))
      (proj2 (VTmEq_at hx h _ _ _ hσ)) (proj2 (VTmEq_at hy h _ _ _ hσ))).
  Qed.

End Id.
