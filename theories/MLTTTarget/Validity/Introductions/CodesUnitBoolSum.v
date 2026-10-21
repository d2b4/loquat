(** Validity of the computation rules of D5's codes of unit, booleans
    and sums: the decoding of each is valid-convertible to the type it
    names, and its lift is valid-equal to the code of the next universe
    whose parts are the lifts of its parts.

    Source: Written here, in the form of D5's
    MLTTTarget.Validity.Introductions.Decoding and .LiftCodes (D3's,
    after LogRel-Coq at commit 9ca549d, natElimZeroValid).

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Expansion, MLTTTarget.Validity.Introductions.Universe, .Unit,
    .Bool, .Sum.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import
  Universe Unit Bool Sum.

Section CodesUnitBoolSum.
  Context `{GenericTypingProperties}.

  (** ** Decoding *)

  Theorem VTyEq_El_cUnit {l Γ j} :
    [||-v Γ] -> [Γ ||-v<l> tEl (cUnit j) ≅ tUnit].
  Proof.
    intros [S h]; apply (VTyEq_red_l h (VTyEq_unit (ex_intro _ S h))).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redty_elUnit wfΔ)).
  Qed.

  Theorem VTyEq_El_cBool {l Γ j} :
    [||-v Γ] -> [Γ ||-v<l> tEl (cBool j) ≅ tBool].
  Proof.
    intros [S h]; apply (VTyEq_red_l h (VTyEq_bool (ex_intro _ S h))).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redty_elBool wfΔ)).
  Qed.

  Theorem VTyEq_El_cSum {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ||-v<l> b : U j] ->
    [Γ ||-v<j> tEl (cSum a b) ≅ tSum (tEl a) (tEl b)].
  Proof.
    intros ha hb; destruct (VTmEq_ctx ha) as [S h].
    apply (VTyEq_red_l h (VTyEq_sum (VTyEq_El ha) (VTyEq_El hb))).
    intros Δ σ σ' hσ.
    destruct (escape_RedTmEq (proj2 (VTmEq_at ha h _ _ _ hσ))) as [[tya _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hb h _ _ _ hσ))) as [[tyb _ _]].
    exact (inhabits (redty_elSum tya tyb)).
  Qed.

  (** ** Lifts *)

  Theorem VTmEq_cLift_cUnit {l Γ j} :
    [||-v Γ] -> S j < l ->
    [Γ ||-v<l> cLift (cUnit j) ≅ cUnit (S j) : U (S j)].
  Proof.
    intros [S h] hl; apply (VTmEq_red_l h (VTmEq_cUnit (ex_intro _ S h) hl)).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redtm_liftUnit wfΔ)).
  Qed.

  Theorem VTmEq_cLift_cBool {l Γ j} :
    [||-v Γ] -> S j < l ->
    [Γ ||-v<l> cLift (cBool j) ≅ cBool (S j) : U (S j)].
  Proof.
    intros [S h] hl; apply (VTmEq_red_l h (VTmEq_cBool (ex_intro _ S h) hl)).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redtm_liftBool wfΔ)).
  Qed.

  Theorem VTmEq_cLift_cSum {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ||-v<l> b : U j] -> S j < l ->
    [Γ ||-v<l> cLift (cSum a b) ≅ cSum (cLift a) (cLift b) : U (S j)].
  Proof.
    intros ha hb hl; destruct (VTmEq_ctx ha) as [S h].
    apply (VTmEq_red_l h
      (VTmEq_cSum (VTmEq_cLift hl ha) (VTmEq_cLift hl hb) hl)).
    intros Δ σ σ' hσ.
    destruct (escape_RedTmEq (proj2 (VTmEq_at ha h _ _ _ hσ))) as [[tya _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hb h _ _ _ hσ))) as [[tyb _ _]].
    exact (inhabits (redtm_liftSum tya tyb)).
  Qed.

End CodesUnitBoolSum.
