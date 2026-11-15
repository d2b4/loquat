(** Reducible natural numbers of D5: the type ℕ and its code, zero and
    successor, and the recursor applied to reducible arguments.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Nat.v at commit 9ca549d, its
    natRed, natTermRed, zeroRed, succRed and natElimRedEq; the
    recursor's proof is LibLogRel's LogRelIntroNatProp.v, of which
    [RedTmEq_natElim] is the instance at this relation.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Nat,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Pi.
From Loquat.LibLogRel Require LogRelIntroNatProp.

Section Nat.
  Context `{GenericTypingProperties}.

  (** ** The type *)

  Theorem RedTyEq_nat {l Γ} : [|- Γ] -> [Γ ||-<l> tNat].
  Proof.
    intros wfΓ; exists (NatRedTmEq Γ).
    unshelve eapply LRNat; [|apply RelEquiv_refl].
    constructor; apply redtywf_refl, wft_nat, wfΓ.
  Qed.

  Lemma RedTmEq_nat_inv {l Γ n n'} :
    [Γ ||-<l> n ≅ n' : tNat] -> NatRedTmEq Γ n n'.
  Proof. intros [R [h hn]]; exact (proj1 (LogRel_nat_inv h n n') hn). Qed.

  Lemma RedTmEq_nat_intro {l Γ n n'} :
    [|- Γ] -> NatRedTmEq Γ n n' -> [Γ ||-<l> n ≅ n' : tNat].
  Proof.
    intros wfΓ hn; destruct (RedTyEq_nat (l := l) wfΓ) as [R h].
    exists R; split; [exact h|]; exact (proj2 (LogRel_nat_inv h n n') hn).
  Qed.

  (** ** Zero and successor *)

  Theorem RedTmEq_zero {l Γ} : [|- Γ] -> [Γ ||-<l> tZero : tNat].
  Proof.
    intros wfΓ; apply RedTmEq_nat_intro; [exact wfΓ|].
    apply (Build_NatRedTmEq _ tZero tZero);
      [apply redtmwf_refl, ty_zero, wfΓ|apply redtmwf_refl, ty_zero, wfΓ
      |apply convtm_zero, wfΓ|constructor].
  Qed.

  Theorem RedTmEq_succ {l Γ n n'} :
    [Γ ||-<l> n ≅ n' : tNat] -> [Γ ||-<l> tSucc n ≅ tSucc n' : tNat].
  Proof.
    intros hn; destruct (escape_RedTmEq hn) as [[tyn tyn' cn]].
    apply RedTmEq_nat_intro; [exact (wfc_ty tyn)|].
    apply (Build_NatRedTmEq _ (tSucc n) (tSucc n'));
      [apply redtmwf_refl, ty_succ, tyn|apply redtmwf_refl, ty_succ, tyn'
      |apply convtm_succ, cn|].
    constructor; exact (RedTmEq_nat_inv hn).
  Qed.

  (** ** The code *)

  Theorem RedTmEq_cNat {l Γ j} : [|- Γ] -> j < l -> [Γ ||-<l> cNat j : U j].
  Proof.
    intros wfΓ hj.
    pose proof (redtmwf_lifts (a := cNat j) (fun n => cNat (n + j))
      (inhabits (redtmwf_refl (ty_cNat wfΓ))) (fun n => inhabits (ty_cNat wfΓ))
      (fun n => inhabits (redtm_liftNat wfΓ))) as r.
    refine (RedTmEq_U_intro_red _ _ (fun _ => tNat) (fun _ => tNat) hj r r
      (fun _ => NatCode) (fun _ => NatCode) _ _ _ _).
    - intros n; constructor; apply convtm_cNat, wfΓ.
    - intros n; constructor; apply redty_elNat, wfΓ.
    - intros n; constructor; apply redty_elNat, wfΓ.
    - intros; exact (RedTyEq_nat wfΓ).
  Qed.

  (** ** The recursor *)

  Lemma elimSuccHypTy_subst1 (P n : term) :
    (arr P P[tSucc (tRel 0)]⇑)[n..] = arr P[n..] P[(tSucc n)..].
  Proof. now bsimpl. Qed.

  (** The step applied to a predecessor and to the recursive call, at
      the family's instance at the successor. *)
  Lemma RedTmEq_app_step {l Γ P hs hs' n n' r r'} :
    [Γ ||-<l> hs ≅ hs' : elimSuccHypTy P] -> [Γ ||-<l> n ≅ n' : tNat] ->
    [Γ ||-<l> r ≅ r' : P[n..]] ->
    [Γ ||-<l> tApp (tApp hs n) r ≅ tApp (tApp hs' n') r' : P[(tSucc n)..]].
  Proof.
    intros hhs hrn ih.
    pose proof (RedTmEq_app hhs hrn) as h1.
    rewrite elimSuccHypTy_subst1 in h1.
    pose proof (RedTmEq_app h1 ih) as h2.
    replace (P[(tSucc n)..]⟨↑⟩[r..]) with P[(tSucc n)..] in h2 by (now bsimpl).
    exact h2.
  Qed.

  Section NatElim.
    Context {l Γ P Q hz hz' hs hs'}
      (tyP : [Γ ,, tNat |- P]) (tyQ : [Γ ,, tNat |- Q])
      (cPQ : [Γ ,, tNat |- P ≅ Q])
      (hPQ : forall m m', [Γ ||-<l> m ≅ m' : tNat] ->
        [Γ ||-<l> P[m..] ≅ Q[m'..]])
      (hhz : [Γ ||-<l> hz ≅ hz' : P[tZero..]])
      (hSuc : [Γ ||-<l> elimSuccHypTy P ≅ elimSuccHypTy Q])
      (hhs : [Γ ||-<l> hs ≅ hs' : elimSuccHypTy P]).

    (** LibLogRel's eliminator at this relation. *)
    Theorem RedTmEq_natElim {n n'} :
      [Γ ||-<l> n ≅ n' : tNat] ->
      [Γ ||-<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : P[n..]].
    Proof.
      exact (LogRelIntroNatProp.RedTmEq_natElim_prop RedTyEq RedTmEq
        (fun _ _ _ _ _ h => escape_RedTmEq h) (fun _ _ _ _ h => escape_RedTyEq h)
        (fun _ _ _ _ h => RedTyEq_sym h) (fun _ _ _ _ _ h h' => RedTyEq_trans h h')
        (fun _ _ _ _ h => RedTyEq_refl_l h) (fun _ _ _ _ _ h => RedTmEq_sym h)
        (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h') (fun _ _ _ _ _ h => RedTmEq_refl_l h)
        (fun _ _ _ _ _ _ h h' => RedTmEq_conv h h')
        (fun _ _ _ _ _ _ _ h r r' => RedTmEq_redSubst h r r')
        (fun _ _ _ _ _ h e e' t t' c => RedTmEq_neu h e e' t t' c)
        (fun _ _ _ _ h => RedTmEq_nat_inv h) (fun _ _ _ _ w h => RedTmEq_nat_intro w h)
        (fun _ _ w => RedTmEq_zero w) (fun _ _ _ _ h => RedTmEq_succ h)
        (fun _ _ _ _ _ _ _ _ _ h hn hr => RedTmEq_app_step h hn hr)
        (fun _ _ _ _ => eq_refl) tyP tyQ cPQ hPQ hhz hSuc hhs).
    Qed.

  End NatElim.

End Nat.
