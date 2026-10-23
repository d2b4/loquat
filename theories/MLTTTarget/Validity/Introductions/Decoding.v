(** Validity of D5's codes of universes and of the computation rules of
    decoding: the code [cU j k] is valid, and the decoding of each code
    D5 shares with D3 is valid-convertible to the type it names.

    Source: Written here. LogRel-Coq's universes are à la Russell and
    have no decoding; the proofs follow its use of weak-head expansion
    for computation rules (theories/Validity/Introductions/Nat.v at
    commit 9ca549d, natElimZeroValid).

    The file is D3's MLTTUniverses.Validity.Introductions.Decoding,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Codes,
    MLTTTarget.Validity.Validity, .Properties, .Structural, .Substitution,
    .Expansion, MLTTTarget.Validity.Introductions.Nat, .Empty, .Pi, .Sigma,
    .Id, MLTTTarget.Validity.Introductions.Universe.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Codes.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import
  Universe Nat Empty Pi Sigma Id.

Section Decoding.
  Context `{GenericTypingProperties}.

  Theorem VTmEq_cU {l Γ j k} :
    [||-v Γ] -> k < j -> j < l -> [Γ ||-v<l> cU j k : U j].
  Proof.
    intros [S h] hk hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_U wfΔ hj)|exact (RedTmEq_cU wfΔ hk hj)].
  Qed.

  (** ** Decoding of codes without parts *)

  Theorem VTyEq_El_cU {Γ j k} :
    [||-v Γ] -> k < j -> [Γ ||-v<j> tEl (cU j k) ≅ U k].
  Proof.
    intros [S h] hk; apply (VTyEq_red_l h (VTyEq_U (ex_intro _ S h) hk)).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redty_elU wfΔ hk)).
  Qed.

  Theorem VTyEq_El_cNat {l Γ j} :
    [||-v Γ] -> [Γ ||-v<l> tEl (cNat j) ≅ tNat].
  Proof.
    intros [S h]; apply (VTyEq_red_l h (VTyEq_nat (ex_intro _ S h))).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redty_elNat wfΔ)).
  Qed.

  Theorem VTyEq_El_cEmpty {l Γ j} :
    [||-v Γ] -> [Γ ||-v<l> tEl (cEmpty j) ≅ tEmpty].
  Proof.
    intros [S h]; apply (VTyEq_red_l h (VTyEq_empty (ex_intro _ S h))).
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    exact (inhabits (redty_elEmpty wfΔ)).
  Qed.

  (** ** Decoding of codes with parts *)

  (** The typing of a code family under a substitution. *)
  Lemma VTmEq_codeFam_ty {l Γ j a b S S' Δ σ σ'} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] ->
    VCtx Γ S -> VCtx (Γ ,, tEl a) S' -> S Δ σ σ' ->
    inhabited ([Δ |- a[σ] : U j] × [Δ ,, tEl a[σ] |- b[up_term_term σ] : U j]).
  Proof.
    intros ha hb h h' hσ.
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_RedTmEq (proj2 (VTmEq_at ha h _ _ _ hσ))) as [[tya _ _]].
    pose proof (VCtx_refl_l h' hup) as hup'.
    destruct (escape_RedTmEq (proj2 (VTmEq_at hb h' _ _ _ hup'))) as [[tyb _ _]].
    exact (inhabits (tya, tyb)).
  Qed.

  Theorem VTyEq_El_cProd {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] ->
    [Γ ||-v<j> tEl (cProd a b) ≅ tProd (tEl a) (tEl b)].
  Proof.
    intros ha hb.
    destruct (VTmEq_ctx ha) as [S h]; destruct (VTmEq_ctx hb) as [S' h'].
    apply (VTyEq_red_l h (VTyEq_prod (VTyEq_El ha) (VTyEq_El hb))).
    intros Δ σ σ' hσ.
    destruct (VTmEq_codeFam_ty ha hb h h' hσ) as [[tya tyb]].
    exact (inhabits (redty_elProd tya tyb)).
  Qed.

  Theorem VTyEq_El_cSig {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] ->
    [Γ ||-v<j> tEl (cSig a b) ≅ tSig (tEl a) (tEl b)].
  Proof.
    intros ha hb.
    destruct (VTmEq_ctx ha) as [S h]; destruct (VTmEq_ctx hb) as [S' h'].
    apply (VTyEq_red_l h (VTyEq_sig (VTyEq_El ha) (VTyEq_El hb))).
    intros Δ σ σ' hσ.
    destruct (VTmEq_codeFam_ty ha hb h h' hσ) as [[tya tyb]].
    exact (inhabits (redty_elSig tya tyb)).
  Qed.

  Theorem VTyEq_El_cId {l Γ j a x y} :
    [Γ ||-v<l> a : U j] -> [Γ ||-v<j> x : tEl a] -> [Γ ||-v<j> y : tEl a] ->
    [Γ ||-v<j> tEl (cId a x y) ≅ tId (tEl a) x y].
  Proof.
    intros ha hx hy; destruct (VTmEq_ctx ha) as [S h].
    apply (VTyEq_red_l h (VTyEq_Id (VTyEq_El ha) hx hy)).
    intros Δ σ σ' hσ.
    destruct (escape_RedTmEq (proj2 (VTmEq_at ha h _ _ _ hσ))) as [[tya _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hx h _ _ _ hσ))) as [[tyx _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hy h _ _ _ hσ))) as [[tyy _ _]].
    exact (inhabits (redty_elId tya tyx tyy)).
  Qed.

End Decoding.
