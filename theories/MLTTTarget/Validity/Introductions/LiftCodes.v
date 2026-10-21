(** Validity of the computation rules of D5's lifts: the lift of each
    code is valid-equal to the code of the next universe whose parts
    are the lifts of its parts.

    Source: Written here. LogRel-Coq's universes are à la Russell and
    have no lifts; the proofs follow its use of weak-head expansion for
    computation rules (theories/Validity/Introductions/Nat.v at commit
    9ca549d, natElimZeroValid).

    The file is D3's MLTTUniverses.Validity.Introductions.LiftCodes,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Expansion, MLTTTarget.Validity.Introductions.Universe, .Nat,
    .Empty, .Pi, .Sigma, .Id, .Decoding, Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import
  Universe Nat Empty Pi Sigma Id Decoding.

Section LiftCodes.
  Context `{GenericTypingProperties}.

  (** ** Codes without parts *)

  Theorem VTmEq_cLift_cU {l Γ j k} :
    [||-v Γ] -> k < j -> S j < l ->
    [Γ ||-v<l> cLift (cU j k) ≅ cU (S j) k : U (S j)].
  Proof.
    intros [S h] hk hl.
    apply (VTmEq_red_l h
      (VTmEq_cU (ex_intro _ S h) (Nat.lt_lt_succ_r _ _ hk) hl)).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redtm_liftU wfΔ hk)).
  Qed.

  Theorem VTmEq_cLift_cNat {l Γ j} :
    [||-v Γ] -> S j < l -> [Γ ||-v<l> cLift (cNat j) ≅ cNat (S j) : U (S j)].
  Proof.
    intros [S h] hl; apply (VTmEq_red_l h (VTmEq_cNat (ex_intro _ S h) hl)).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redtm_liftNat wfΔ)).
  Qed.

  Theorem VTmEq_cLift_cEmpty {l Γ j} :
    [||-v Γ] -> S j < l ->
    [Γ ||-v<l> cLift (cEmpty j) ≅ cEmpty (S j) : U (S j)].
  Proof.
    intros [S h] hl; apply (VTmEq_red_l h (VTmEq_cEmpty (ex_intro _ S h) hl)).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redtm_liftEmpty wfΔ)).
  Qed.

  (** ** Codes with parts *)

  (** The lift of a code family is a family over the decoding of the
      lifted code. *)
  Lemma VTmEq_cLift_fam {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] -> S j < l ->
    [Γ ,, tEl (cLift a) ||-v<l> cLift b : U (S j)].
  Proof.
    intros ha hb hl.
    destruct (VTmEq_ctx ha) as [S h]; destruct (VTmEq_ctx hb) as [S' h'].
    pose proof (VTyEq_at (VTyEq_sym (VTyEq_El_lift ha)) h) as hEl.
    exact (VTmEq_ctx_conv h' (VCtx_conv_snoc h h h' hEl) (VTmEq_cLift hl hb)).
  Qed.

  Theorem VTmEq_cLift_cProd {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] -> S j < l ->
    [Γ ||-v<l> cLift (cProd a b) ≅ cProd (cLift a) (cLift b) : U (S j)].
  Proof.
    intros ha hb hl.
    destruct (VTmEq_ctx ha) as [S h]; destruct (VTmEq_ctx hb) as [S' h'].
    apply (VTmEq_red_l h
      (VTmEq_cProd (VTmEq_cLift hl ha) (VTmEq_cLift_fam ha hb hl) hl)).
    intros Δ σ σ' hσ.
    destruct (VTmEq_codeFam_ty ha hb h h' hσ) as [[tya tyb]].
    exact (inhabits (redtm_liftProd tya tyb)).
  Qed.

  Theorem VTmEq_cLift_cSig {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] -> S j < l ->
    [Γ ||-v<l> cLift (cSig a b) ≅ cSig (cLift a) (cLift b) : U (S j)].
  Proof.
    intros ha hb hl.
    destruct (VTmEq_ctx ha) as [S h]; destruct (VTmEq_ctx hb) as [S' h'].
    apply (VTmEq_red_l h
      (VTmEq_cSig (VTmEq_cLift hl ha) (VTmEq_cLift_fam ha hb hl) hl)).
    intros Δ σ σ' hσ.
    destruct (VTmEq_codeFam_ty ha hb h h' hσ) as [[tya tyb]].
    exact (inhabits (redtm_liftSig tya tyb)).
  Qed.

  Theorem VTmEq_cLift_cId {l Γ j a x y} :
    [Γ ||-v<l> a : U j] -> [Γ ||-v<j> x : tEl a] -> [Γ ||-v<j> y : tEl a] ->
    S j < l -> [Γ ||-v<l> cLift (cId a x y) ≅ cId (cLift a) x y : U (S j)].
  Proof.
    intros ha hx hy hl; destruct (VTmEq_ctx ha) as [S h].
    pose proof (VTyEq_El_lift ha) as hEl.
    pose proof (VTmEq_cumu (Nat.le_succ_diag_r j) (VTmEq_conv hEl hx)) as hx'.
    pose proof (VTmEq_cumu (Nat.le_succ_diag_r j) (VTmEq_conv hEl hy)) as hy'.
    apply (VTmEq_red_l h (VTmEq_cId (VTmEq_cLift hl ha) hx' hy' hl)).
    intros Δ σ σ' hσ.
    destruct (escape_RedTmEq (proj2 (VTmEq_at ha h _ _ _ hσ))) as [[tya _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hx h _ _ _ hσ))) as [[tyx _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hy h _ _ _ hσ))) as [[tyy _ _]].
    exact (inhabits (redtm_liftId tya tyx tyy)).
  Qed.

End LiftCodes.
