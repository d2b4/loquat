(** Validity of D5's unit type: in a valid context, the unit type is a
    valid type at every level, [tTt] is valid, any two valid terms of
    the unit type are valid-convertible (η), and the code [cUnit j] is
    a valid term of [U j].

    Source: Written here, in the form of D5's
    MLTTTarget.Validity.Introductions.Nat and .Empty (after LogRel-Coq
    at commit 9ca549d, its natValid and zeroValid), for the reducible
    unit type of MLTTTarget.LogicalRelation.Introductions.Unit.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Symmetry, .Conversion,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Unit,
    MLTTTarget.Validity.Validity, .Properties, .Structural.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Unit.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural.

Section Unit.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_unit {l Γ} : [||-v Γ] -> [Γ ||-v<l> tUnit].
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ]; exact (RedTyEq_unit wfΔ).
  Qed.

  Theorem VTmEq_tt {l Γ} : [||-v Γ] -> [Γ ||-v<l> tTt : tUnit].
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_unit wfΔ)|exact (RedTmEq_tt wfΔ)].
  Qed.

  (** η: two valid terms of the unit type are valid-convertible. *)
  Theorem VTmEq_unit_eta {l Γ t u} :
    [Γ ||-v<l> t : tUnit] -> [Γ ||-v<l> u : tUnit] ->
    [Γ ||-v<l> t ≅ u : tUnit].
  Proof.
    intros [S [h ht]] hu; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (ht _ _ _ hσ) as [hU htσ]; split; [exact hU|].
    destruct (VTmEq_at hu h _ _ _ hσ) as [_ huσ].
    exact (RedTmEq_unit_eta (RedTmEq_refl_l htσ)
      (RedTmEq_refl_l (RedTmEq_sym huσ))).
  Qed.

  Theorem VTmEq_cUnit {l Γ j} :
    [||-v Γ] -> j < l -> [Γ ||-v<l> cUnit j : U j].
  Proof.
    intros [S h] hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_U wfΔ hj)|exact (RedTmEq_cUnit wfΔ hj)].
  Qed.

End Unit.
