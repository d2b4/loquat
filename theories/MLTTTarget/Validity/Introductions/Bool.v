(** Validity of D5's booleans: in a valid context, the booleans are a
    valid type at every level, [tTrue] and [tFalse] are valid, the code
    [cBool j] is a valid term of [U j], the eliminator maps valid
    arguments to valid results, and its β rules are valid.

    Source: Written here, in the form of D5's
    MLTTTarget.Validity.Introductions.Nat (after LogRel-Coq at commit
    9ca549d, its natValid, zeroValid, natElimCongValid and
    natElimZeroValid), for the reducible booleans of
    MLTTTarget.LogicalRelation.Introductions.Bool.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Bool,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution, .Expansion.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Bool.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution Expansion.

Section Bool.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_bool {l Γ} : [||-v Γ] -> [Γ ||-v<l> tBool].
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ]; exact (RedTyEq_bool wfΔ).
  Qed.

  Theorem VTmEq_true {l Γ} : [||-v Γ] -> [Γ ||-v<l> tTrue : tBool].
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_bool wfΔ)|exact (RedTmEq_true wfΔ)].
  Qed.

  Theorem VTmEq_false {l Γ} : [||-v Γ] -> [Γ ||-v<l> tFalse : tBool].
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_bool wfΔ)|exact (RedTmEq_false wfΔ)].
  Qed.

  Theorem VTmEq_cBool {l Γ j} :
    [||-v Γ] -> j < l -> [Γ ||-v<l> cBool j : U j].
  Proof.
    intros [S h] hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_U wfΔ hj)|exact (RedTmEq_cBool wfΔ hj)].
  Qed.

  (** The eliminator. *)
  Theorem VTmEq_boolElim {l Γ P Q ht ht' hf hf' b b'} :
    [Γ ,, tBool ||-v<l> P ≅ Q] ->
    [Γ ||-v<l> ht ≅ ht' : P[tTrue..]] ->
    [Γ ||-v<l> hf ≅ hf' : P[tFalse..]] ->
    [Γ ||-v<l> b ≅ b' : tBool] ->
    [Γ ||-v<l> tBoolElim P ht hf b ≅ tBoolElim Q ht' hf' b' : P[b..]].
  Proof.
    intros hPQ hht hhf hb.
    pose proof (VTyEq_subst1 (VTyEq_refl_l hPQ)
      (VTmEq_trans hb (VTmEq_sym hb))) as hPb.
    destruct (VTyEq_ctx hPQ) as [S' h'].
    destruct hb as [S [h hb]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VTyEq_at hPb h _ _ _ hσ)|].
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hPQ h' _ _ _ hup)) as [[tyP tyQ cPQ]].
    destruct (VTmEq_at hht h _ _ _ hσ) as [_ htσ].
    destruct (VTmEq_at hhf h _ _ _ hσ) as [_ hfσ].
    destruct (hb _ _ _ hσ) as [_ hbσ].
    rewrite singleSubstComm' in htσ, hfσ |- *; cbn.
    refine (RedTmEq_boolElim tyP tyQ cPQ _ htσ hfσ hbσ).
    intros m m' hm; rewrite 2!up_single_subst.
    exact (VTyEq_at hPQ h' _ _ _ (VCtx_scons h' h hσ hm)).
  Qed.

  (** ** The β rules of the eliminator *)

  (** The typing of the eliminator's arguments under a substitution. *)
  Lemma VTmEq_boolElim_ty {l Γ P ht hf S Δ σ σ'} :
    [Γ ,, tBool ||-v<l> P] -> [Γ ||-v<l> ht : P[tTrue..]] ->
    [Γ ||-v<l> hf : P[tFalse..]] -> VCtx Γ S -> S Δ σ σ' ->
    inhabited ([Δ ,, tBool |- P[up_term_term σ]] ×
      [Δ |- ht[σ] : P[up_term_term σ][tTrue..]] ×
      [Δ |- hf[σ] : P[up_term_term σ][tFalse..]]).
  Proof.
    intros hP hht hhf h hσ; destruct (VTyEq_ctx hP) as [S' h'].
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hP h' _ _ _ (VCtx_refl_l h' hup)))
      as [[tyP _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hht h _ _ _ hσ))) as [[tyt _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhf h _ _ _ hσ))) as [[tyf _ _]].
    rewrite singleSubstComm' in tyt, tyf.
    exact (inhabits (tyP, tyt, tyf)).
  Qed.

  Theorem VTmEq_boolElim_true {l Γ P ht hf} :
    [Γ ,, tBool ||-v<l> P] -> [Γ ||-v<l> ht : P[tTrue..]] ->
    [Γ ||-v<l> hf : P[tFalse..]] ->
    [Γ ||-v<l> tBoolElim P ht hf tTrue ≅ ht : P[tTrue..]].
  Proof.
    intros hP hht hhf; destruct (VTmEq_ctx hht) as [S h].
    apply (VTmEq_red_l h hht); intros Δ σ σ' hσ.
    destruct (VTmEq_boolElim_ty hP hht hhf h hσ) as [[tyP [tyt tyf]]].
    rewrite singleSubstComm'; cbn.
    exact (inhabits (redtm_boolElimTrue tyP tyt tyf)).
  Qed.

  Theorem VTmEq_boolElim_false {l Γ P ht hf} :
    [Γ ,, tBool ||-v<l> P] -> [Γ ||-v<l> ht : P[tTrue..]] ->
    [Γ ||-v<l> hf : P[tFalse..]] ->
    [Γ ||-v<l> tBoolElim P ht hf tFalse ≅ hf : P[tFalse..]].
  Proof.
    intros hP hht hhf; destruct (VTmEq_ctx hhf) as [S h].
    apply (VTmEq_red_l h hhf); intros Δ σ σ' hσ.
    destruct (VTmEq_boolElim_ty hP hht hhf h hσ) as [[tyP [tyt tyf]]].
    rewrite singleSubstComm'; cbn.
    exact (inhabits (redtm_boolElimFalse tyP tyt tyf)).
  Qed.

End Bool.
