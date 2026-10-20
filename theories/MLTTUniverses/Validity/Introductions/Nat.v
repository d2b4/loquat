(** Validity of D3's natural numbers: in a valid context, ℕ is a valid
    type at every level, zero and the successors of valid terms are
    valid, the code [cNat j] is a valid term of [U j], and the
    recursor maps valid arguments to valid results.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Nat.v at commit 9ca549d (natValid,
    natValidU, zeroValid, succValid, natElimCongValid). The recursor
    takes the validity of its successor case's type as a hypothesis,
    as [RedTmEq_natElim] takes its reducibility, where LogRel-Coq
    derives it from the validity of Π types.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Escape,
    MLTTUniverses.LogicalRelation.Introductions.Universe, .Nat,
    MLTTUniverses.TypingProperties.Substitution,
    MLTTUniverses.Validity.Validity, .Properties, .Structural,
    .Substitution.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Escape.
From Loquat.MLTTUniverses.LogicalRelation.Introductions Require Import
  Universe Nat.
From Loquat.MLTTUniverses.TypingProperties Require Import Substitution.
From Loquat.MLTTUniverses.Validity Require Import Validity Properties
  Structural Substitution.

Section Nat.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_nat {l Γ} : [||-v Γ] -> [Γ ||-v<l> tNat].
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ]; exact (RedTyEq_nat wfΔ).
  Qed.

  Theorem VTmEq_zero {l Γ} : [||-v Γ] -> [Γ ||-v<l> tZero : tNat].
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_nat wfΔ)|exact (RedTmEq_zero wfΔ)].
  Qed.

  Theorem VTmEq_succ {l Γ n n'} :
    [Γ ||-v<l> n ≅ n' : tNat] -> [Γ ||-v<l> tSucc n ≅ tSucc n' : tNat].
  Proof.
    intros [S [h hn]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (hn _ _ _ hσ) as [hN hnσ].
    split; [exact hN|exact (RedTmEq_succ hnσ)].
  Qed.

  Theorem VTmEq_cNat {l Γ j} : [||-v Γ] -> j < l -> [Γ ||-v<l> cNat j : U j].
  Proof.
    intros [S h] hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_U wfΔ hj)|exact (RedTmEq_cNat wfΔ hj)].
  Qed.

  (** The recursor. *)
  Theorem VTmEq_natElim {l Γ P Q hz hz' hs hs' n n'} :
    [Γ ,, tNat ||-v<l> P ≅ Q] ->
    [Γ ||-v<l> hz ≅ hz' : P[tZero..]] ->
    [Γ ||-v<l> elimSuccHypTy P ≅ elimSuccHypTy Q] ->
    [Γ ||-v<l> hs ≅ hs' : elimSuccHypTy P] ->
    [Γ ||-v<l> n ≅ n' : tNat] ->
    [Γ ||-v<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : P[n..]].
  Proof.
    intros hPQ hhz hSuc hhs hn.
    pose proof (VTyEq_subst1 (VTyEq_refl_l hPQ)
      (VTmEq_trans hn (VTmEq_sym hn))) as hPn.
    destruct (VTyEq_ctx hPQ) as [S' h'].
    destruct hn as [S [h hn]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VTyEq_at hPn h _ _ _ hσ)|].
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hPQ h' _ _ _ hup)) as [[tyP tyQ cPQ]].
    destruct (VTmEq_at hhz h _ _ _ hσ) as [_ hzσ].
    pose proof (VTyEq_at hSuc h _ _ _ hσ) as hSucσ.
    destruct (VTmEq_at hhs h _ _ _ hσ) as [_ hsσ].
    destruct (hn _ _ _ hσ) as [_ hnσ].
    rewrite <- 2!elimSuccHypTy_subst in hSucσ.
    rewrite <- elimSuccHypTy_subst in hsσ.
    rewrite singleSubstComm' in hzσ |- *; cbn.
    refine (RedTmEq_natElim tyP tyQ cPQ _ hzσ hSucσ hsσ hnσ).
    intros m m' hm; rewrite 2!up_single_subst.
    exact (VTyEq_at hPQ h' _ _ _ (VCtx_scons h' h hσ hm)).
  Qed.

End Nat.
