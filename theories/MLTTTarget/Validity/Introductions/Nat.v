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
    LogRel-Coq. The theorems are instances of LibLogRel's
    ValidityIntroNatProp, at D5's terms and relation.

    The file is D3's MLTTUniverses.Validity.Introductions.Nat,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Conversion Neutral Symmetry Transitivity Weakening.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Nat.
From Loquat.MLTTTarget.TypingProperties Require Import SubstitutionPremises.
From Loquat.MLTTTarget.Validity Require Import Validity Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import Pi.
From Loquat.LibLogRel Require ValidityIntroNatProp.

Section Nat.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_tytrans := (fun _ _ _ _ _ _ h h' => RedTyEq_trans h h').
  Local Notation h_wk := (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h).
  Local Notation h_escty := (fun _ _ _ _ h => escape_RedTyEq h).
  Local Notation h_esctm := (fun _ _ _ _ _ h => escape_RedTmEq h).
  Local Notation h_var0 := (fun _ _ _ _ h c t => RedTmEq_var0 h c t).

  (** The syntax's equations and the relation's rules for ℕ. *)
  Local Notation e_nat := (fun _ => eq_refl).
  Local Notation e_zero := (fun _ => eq_refl).
  Local Notation e_succ := (fun _ _ => eq_refl).
  Local Notation e_elim := (fun _ _ _ _ _ => eq_refl).
  Local Notation e_hyp := (fun _ => eq_refl).
  Local Notation e_hyp_subst := (fun P σ => eq_sym (@elimSuccHypTy_subst P σ)).
  Local Notation h_nat := (fun _ _ w => RedTyEq_nat w).
  Local Notation h_succ := (fun _ _ _ _ h => RedTmEq_succ h).
  Local Notation h_elim := (fun _ _ _ _ _ _ _ _ _ _ tyP tyQ cPQ hPQ hz hSuc hs hn =>
    RedTmEq_natElim tyP tyQ cPQ hPQ hz hSuc hs hn).
  Local Notation red := (fun Γ t u A => [Γ |- t ⤳* u : A]).

  Theorem VTyEq_nat {l Γ} : [||-v Γ] -> [Γ ||-v<l> tNat].
  Proof.
    exact (ValidityIntroNatProp.VTyEq_nat_prop (Nat := tNat) e_nat RedTyEq RedTmEq h_nat).
  Qed.

  Theorem VTmEq_zero {l Γ} : [||-v Γ] -> [Γ ||-v<l> tZero : tNat].
  Proof.
    exact (ValidityIntroNatProp.VTmEq_zero_prop (Nat := tNat) (Zero := tZero) e_nat e_zero
      RedTyEq RedTmEq h_nat (fun _ _ w => RedTmEq_zero w)).
  Qed.

  Theorem VTmEq_succ {l Γ n n'} :
    [Γ ||-v<l> n ≅ n' : tNat] -> [Γ ||-v<l> tSucc n ≅ tSucc n' : tNat].
  Proof.
    exact (ValidityIntroNatProp.VTmEq_succ_prop (Nat := tNat) (Succ := tSucc) e_nat e_succ
      RedTyEq RedTmEq h_succ).
  Qed.

  Theorem VTmEq_cNat {l Γ j} : [||-v Γ] -> j < l -> [Γ ||-v<l> cNat j : U j].
  Proof.
    exact (ValidityIntroNatProp.VTmEq_nat_code_prop (Sort := tSort) (FLaws := FormerLaws_term)
      cNat (fun _ _ => eq_refl) RedTyEq RedTmEq (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj)
      (fun _ _ _ wfΓ hj => RedTmEq_cNat wfΓ hj)).
  Qed.

  (** The type of the successor case. *)
  Theorem VTyEq_elimSuccHypTy {l Γ P Q} :
    [Γ ,, tNat ||-v<l> P ≅ Q] -> [Γ ||-v<l> elimSuccHypTy P ≅ elimSuccHypTy Q].
  Proof.
    exact (ValidityIntroNatProp.VTyEq_elimSuccHypTy_prop (Rel := tRel) (Prod := tProd)
      (Nat := tNat) (Succ := tSucc) elimSuccHypTy e_nat e_hyp
      (fun P σ => ltac:(now bsimpl)) RedTyEq RedTmEq
      h_level h_refl_l h_nat h_succ (fun _ _ _ _ _ _ h h' => VTyEq_prod h h')
      (fun _ _ _ _ _ _ h h' => VTyEq_arr h h')).
  Qed.

  (** The recursor. *)
  Theorem VTmEq_natElim {l Γ P Q hz hz' hs hs' n n'} :
    [Γ ,, tNat ||-v<l> P ≅ Q] ->
    [Γ ||-v<l> hz ≅ hz' : P[tZero..]] ->
    [Γ ||-v<l> hs ≅ hs' : elimSuccHypTy P] ->
    [Γ ||-v<l> n ≅ n' : tNat] ->
    [Γ ||-v<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : P[n..]].
  Proof.
    exact (ValidityIntroNatProp.VTmEq_natElim_prop (Rel := tRel) (Prod := tProd)
      (Nat := tNat) (Zero := tZero) (Succ := tSucc) (NatElim := tNatElim) elimSuccHypTy
      e_nat e_zero e_elim e_hyp e_hyp_subst (fun P σ => ltac:(now bsimpl)) RedTyEq RedTmEq
      h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_tytrans h_wk h_escty h_var0 h_nat
      h_succ h_elim
      (fun _ _ _ _ _ _ h h' => VTyEq_prod h h')
      (fun _ _ _ _ _ _ h h' => VTyEq_arr h h')).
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
    intros hP hhz hhs h hσ.
    destruct (ValidityIntroNatProp.VTmEq_natElim_ty_prop (Nat := tNat) (Zero := tZero)
      elimSuccHypTy e_nat e_zero e_hyp_subst RedTyEq RedTmEq h_level h_refl_l h_tysym
      h_tmsym h_tmtrans h_conv h_wk h_escty h_esctm h_var0 hP hhz hhs h hσ)
      as [[[tyP tyz] tys]].
    exact (inhabits (tyP, (tyz, tys))).
  Qed.

  Theorem VTmEq_natElim_zero {l Γ P hz hs} :
    [Γ ,, tNat ||-v<l> P] -> [Γ ||-v<l> hz : P[tZero..]] ->
    [Γ ||-v<l> hs : elimSuccHypTy P] ->
    [Γ ||-v<l> tNatElim P hz hs tZero ≅ hz : P[tZero..]].
  Proof.
    exact (ValidityIntroNatProp.VTmEq_natElim_zero_prop (Nat := tNat) (Zero := tZero)
      (NatElim := tNatElim) elimSuccHypTy e_nat e_zero e_elim e_hyp_subst RedTyEq RedTmEq
      h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_wk h_escty h_esctm h_var0 red
      (fun _ _ _ _ tyP tyz tys => redtm_natElimZero tyP tyz tys)
      (fun _ _ _ _ _ _ _ h h' r => VTmEq_red_l h h' r)).
  Qed.

  Theorem VTmEq_natElim_succ {l Γ P hz hs n} :
    [Γ ,, tNat ||-v<l> P] -> [Γ ||-v<l> hz : P[tZero..]] ->
    [Γ ||-v<l> hs : elimSuccHypTy P] -> [Γ ||-v<l> n : tNat] ->
    [Γ ||-v<l> tNatElim P hz hs (tSucc n) ≅
      tApp (tApp hs n) (tNatElim P hz hs n) : P[(tSucc n)..]].
  Proof.
    exact (ValidityIntroNatProp.VTmEq_natElim_succ_prop (Rel := tRel) (Prod := tProd)
      (Lam := tLambda) (App := tApp) (Nat := tNat) (Zero := tZero) (Succ := tSucc)
      (NatElim := tNatElim) elimSuccHypTy e_nat e_zero e_succ e_elim e_hyp e_hyp_subst
      (fun P σ => ltac:(now bsimpl))
      RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_tytrans h_wk
      h_escty h_esctm h_var0 h_nat h_succ h_elim red
      (fun _ _ _ _ _ tyP tyz tys tyn => redtm_natElimSucc tyP tyz tys tyn)
      (fun _ _ _ _ _ _ h h' => VTyEq_prod h h')
      (fun _ _ _ _ _ _ h h' => VTyEq_arr h h')
      (fun _ _ _ _ _ _ _ _ h h' => VTmEq_app h h')
      (fun _ _ _ _ _ _ _ h h' r => VTmEq_red_l h h' r)).
  Qed.

End Nat.
