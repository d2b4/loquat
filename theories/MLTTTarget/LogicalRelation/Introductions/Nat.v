(** Reducible natural numbers of D5: the type ℕ and its code, zero and
    successor, and the recursor applied to reducible arguments.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Nat.v at commit 9ca549d, its
    natRed, natTermRed, zeroRed, succRed and natElimRedEq.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Nat,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Symmetry, .Transitivity,
    .Reduction, .Neutral, .Conversion, .Inversion,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Pi.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Pi.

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

  Section NatElim.
    Context {l Γ P Q hz hz' hs hs'}
      (tyP : [Γ ,, tNat |- P]) (tyQ : [Γ ,, tNat |- Q])
      (cPQ : [Γ ,, tNat |- P ≅ Q])
      (hPQ : forall m m', [Γ ||-<l> m ≅ m' : tNat] ->
        [Γ ||-<l> P[m..] ≅ Q[m'..]])
      (hhz : [Γ ||-<l> hz ≅ hz' : P[tZero..]])
      (hSuc : [Γ ||-<l> elimSuccHypTy P ≅ elimSuccHypTy Q])
      (hhs : [Γ ||-<l> hs ≅ hs' : elimSuccHypTy P]).

    Lemma hPP {m m'} : [Γ ||-<l> m ≅ m' : tNat] -> [Γ ||-<l> P[m..] ≅ P[m'..]].
    Proof.
      intros hm; exact (RedTyEq_trans (hPQ _ _ hm)
        (RedTyEq_sym (hPQ _ _ (RedTmEq_refl_l (RedTmEq_sym hm))))).
    Qed.

    Lemma NatElim_aux n n' : NatRedTmEq Γ n n' ->
      [Γ ||-<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : P[n..]].
    Proof.
      destruct (escape_RedTmEq hhz) as [[tyhz tyhz' chz]].
      destruct (escape_RedTmEq hhs) as [[tyhs tyhs' chs]].
      assert (wfΓ : [|- Γ]) by exact (wfc_ty tyhz).
      destruct (escape_RedTyEq (hPQ _ _ (RedTmEq_zero wfΓ))) as [[_ _ cz]].
      destruct (escape_RedTyEq hSuc) as [[_ _ cs]].
      pose proof (ty_conv tyhz' cz) as tyhzQ.
      pose proof (ty_conv tyhs' cs) as tyhsQ.
      (* The reductions of the right-hand side, at the left-hand type. *)
      assert (redQ : forall m m' m'', [Γ |- P[m..] ≅ Q[m'..]] ->
        [Γ |- m' ⤳* m'' : tNat] ->
        [Γ |- tNatElim Q hz' hs' m' ⤳* tNatElim Q hz' hs' m'' : P[m..]]).
      { intros m m' m'' c r.
        eapply redtm_conv; [eapply redtm_natelim; eassumption|].
        symmetry; exact c. }
      revert n n'; apply (NatRedTmEq_mut_ind Γ
        (fun n n' _ =>
          [Γ ||-<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : P[n..]])
        (fun n n' _ => [Γ ||-<l> n ≅ n' : tNat] ->
          [Γ ||-<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : P[n..]])).
      (* A term reduces to a normal form. *)
      - intros t u nfL nfR redL redR eq prop ih.
        pose proof (RedTmEq_nat_intro (l := l) wfΓ
          (Build_NatRedTmEq _ _ _ redL redR eq prop)) as htu.
        pose proof (RedTmEq_nat_intro (l := l) wfΓ
          (Build_NatRedTmEq _ nfL nfR (redtmwf_refl (tmr_wf_r redL))
            (redtmwf_refl (tmr_wf_r redR)) eq prop)) as hnf.
        assert (htnf : [Γ ||-<l> t ≅ nfL : tNat]).
        { eapply RedTmEq_trans; [|exact (RedTmEq_sym hnf)].
          eapply RedTmEq_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
          apply redtm_refl, (tmr_wf_r redR). }
        destruct (escape_RedTyEq (hPQ _ _ htu)) as [[_ _ ctu]].
        eapply RedTmEq_redSubst.
        + eapply RedTmEq_conv; [exact (hPP htnf)|exact (ih hnf)].
        + eapply redtm_natelim; [exact tyP|exact tyhz|exact tyhs|].
          exact (tmr_wf_red redL).
        + eapply redQ; [exact ctu|exact (tmr_wf_red redR)].
      (* Zero. *)
      - intros _; eapply RedTmEq_redSubst;
          [exact hhz|eapply redtm_natElimZero; eassumption|].
        eapply redtm_conv; [eapply redtm_natElimZero; eassumption|].
        symmetry; exact cz.
      (* Successor: the step function applied to the predecessor and to
         the recursive call. *)
      - intros n n' hn ih _.
        pose proof (RedTmEq_nat_intro (l := l) wfΓ hn) as hrn.
        destruct (escape_RedTmEq hrn) as [[tyn tyn' _]].
        destruct (escape_RedTyEq (hPQ _ _ (RedTmEq_succ hrn))) as [[_ _ csucc]].
        pose proof (RedTmEq_app hhs hrn) as h1.
        rewrite elimSuccHypTy_subst1 in h1.
        pose proof (RedTmEq_app h1 ih) as h2.
        replace (P[(tSucc n)..]⟨↑⟩[(tNatElim P hz hs n)..])
          with P[(tSucc n)..] in h2 by (now bsimpl).
        eapply RedTmEq_redSubst;
          [exact h2|eapply redtm_natElimSucc; eassumption|].
        eapply redtm_conv; [eapply redtm_natElimSucc; eassumption|].
        symmetry; exact csucc.
      (* A neutral: the recursor applied to it is neutral. *)
      - intros n n' tyn tyn' c hrn.
        destruct (escape_RedTyEq (hPQ _ _ hrn)) as [[_ _ cn]].
        apply (RedTmEq_neu (n := tNatElim P hz hs n)
          (n' := tNatElim Q hz' hs' n') (RedTyEq_refl_l (hPP hrn))
          eq_refl eq_refl).
        + eapply ty_natElim; eassumption.
        + eapply ty_conv; [eapply ty_natElim; eassumption|].
          symmetry; exact cn.
        + eapply convneu_natElim; eassumption.
    Qed.

    Theorem RedTmEq_natElim {n n'} :
      [Γ ||-<l> n ≅ n' : tNat] ->
      [Γ ||-<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : P[n..]].
    Proof. intros hn; exact (NatElim_aux n n' (RedTmEq_nat_inv hn)). Qed.

  End NatElim.

End Nat.
