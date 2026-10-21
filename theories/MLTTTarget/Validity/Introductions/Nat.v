(** Validity of D5's natural numbers: in a valid context, ℕ is a valid
    type at every level, zero and the successors of valid terms are
    valid, the code [cNat j] is a valid term of [U j], and the
    recursor maps valid arguments to valid results, the type of its
    successor case being valid when its motive is, and its β rules are
    valid.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Nat.v at commit 9ca549d (natValid,
    natValidU, zeroValid, succValid, natElimCongValid,
    natElimZeroValid, natElimSuccValid). The validity of
    the successor case's type comes from that of Π types, as in
    LogRel-Coq.

    The file is D3's MLTTUniverses.Validity.Introductions.Nat,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Nat,
    MLTTTarget.TypingProperties.SubstitutionPremises,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution, .Expansion, MLTTTarget.Validity.Introductions.Pi.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Nat.
From Loquat.MLTTTarget.TypingProperties Require Import SubstitutionPremises.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import Pi.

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

  (** The type of the successor case. *)
  Theorem VTyEq_elimSuccHypTy {l Γ P Q} :
    [Γ ,, tNat ||-v<l> P ≅ Q] -> [Γ ||-v<l> elimSuccHypTy P ≅ elimSuccHypTy Q].
  Proof.
    intros hPQ; pose proof hPQ as [S' [h' hPQ']].
    inversion h' as [|Γ0 A0 l0 S S1 h hA hS]; subst.
    apply (VTyEq_prod (VTyEq_nat (ex_intro _ S h))), (VTyEq_arr hPQ).
    exists S'; split; [exact h'|]; intros Δ σ σ' hσ.
    destruct (proj1 (hS _ _ _) hσ) as [htl hhd].
    pose proof (VCtx_scons h' h htl (RedTmEq_succ hhd)) as hsσ.
    replace P[tSucc (tRel 0)]⇑[σ] with P[tSucc (σ 0) .: ↑ >> σ] by (now bsimpl).
    replace Q[tSucc (tRel 0)]⇑[σ'] with Q[tSucc (σ' 0) .: ↑ >> σ'] by (now bsimpl).
    exact (hPQ' _ _ _ hsσ).
  Qed.

  (** The recursor. *)
  Theorem VTmEq_natElim {l Γ P Q hz hz' hs hs' n n'} :
    [Γ ,, tNat ||-v<l> P ≅ Q] ->
    [Γ ||-v<l> hz ≅ hz' : P[tZero..]] ->
    [Γ ||-v<l> hs ≅ hs' : elimSuccHypTy P] ->
    [Γ ||-v<l> n ≅ n' : tNat] ->
    [Γ ||-v<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : P[n..]].
  Proof.
    intros hPQ hhz hhs hn.
    pose proof (VTyEq_elimSuccHypTy hPQ) as hSuc.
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

  (** ** The β rules of the recursor *)

  (** The typing of the recursor's arguments under a substitution. *)
  Lemma VTmEq_natElim_ty {l Γ P hz hs S Δ σ σ'} :
    [Γ ,, tNat ||-v<l> P] -> [Γ ||-v<l> hz : P[tZero..]] ->
    [Γ ||-v<l> hs : elimSuccHypTy P] -> VCtx Γ S -> S Δ σ σ' ->
    inhabited ([Δ ,, tNat |- P[up_term_term σ]] ×
      [Δ |- hz[σ] : P[up_term_term σ][tZero..]] ×
      [Δ |- hs[σ] : elimSuccHypTy P[up_term_term σ]]).
  Proof.
    intros hP hhz hhs h hσ; destruct (VTyEq_ctx hP) as [S' h'].
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hP h' _ _ _ (VCtx_refl_l h' hup)))
      as [[tyP _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhz h _ _ _ hσ))) as [[tyz _ _]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhs h _ _ _ hσ))) as [[tys _ _]].
    rewrite singleSubstComm' in tyz; rewrite <- elimSuccHypTy_subst in tys.
    exact (inhabits (tyP, tyz, tys)).
  Qed.

  Theorem VTmEq_natElim_zero {l Γ P hz hs} :
    [Γ ,, tNat ||-v<l> P] -> [Γ ||-v<l> hz : P[tZero..]] ->
    [Γ ||-v<l> hs : elimSuccHypTy P] ->
    [Γ ||-v<l> tNatElim P hz hs tZero ≅ hz : P[tZero..]].
  Proof.
    intros hP hhz hhs; destruct (VTmEq_ctx hhz) as [S h].
    apply (VTmEq_red_l h hhz); intros Δ σ σ' hσ.
    destruct (VTmEq_natElim_ty hP hhz hhs h hσ) as [[tyP [tyz tys]]].
    rewrite singleSubstComm'; cbn.
    exact (inhabits (redtm_natElimZero tyP tyz tys)).
  Qed.

  Theorem VTmEq_natElim_succ {l Γ P hz hs n} :
    [Γ ,, tNat ||-v<l> P] -> [Γ ||-v<l> hz : P[tZero..]] ->
    [Γ ||-v<l> hs : elimSuccHypTy P] -> [Γ ||-v<l> n : tNat] ->
    [Γ ||-v<l> tNatElim P hz hs (tSucc n) ≅
      tApp (tApp hs n) (tNatElim P hz hs n) : P[(tSucc n)..]].
  Proof.
    intros hP hhz hhs hn; destruct (VTmEq_ctx hn) as [S h].
    pose proof (VTmEq_app hhs hn) as hsn.
    rewrite subst_arr in hsn.
    replace P[tSucc (tRel 0)]⇑[n..] with P[(tSucc n)..] in hsn by (now bsimpl).
    pose proof (VTmEq_app hsn (VTmEq_natElim hP hhz hhs hn)) as happ.
    replace P[(tSucc n)..]⟨↑⟩[(tNatElim P hz hs n)..] with P[(tSucc n)..]
      in happ by (now bsimpl).
    apply (VTmEq_red_l h happ); intros Δ σ σ' hσ.
    destruct (VTmEq_natElim_ty hP hhz hhs h hσ) as [[tyP [tyz tys]]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hn h _ _ _ hσ))) as [[tyn _ _]].
    rewrite singleSubstComm'; cbn.
    exact (inhabits (redtm_natElimSucc tyP tyz tys tyn)).
  Qed.

End Nat.
