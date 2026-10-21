(** Reducible booleans of D5: the type and its code, [tTrue] and
    [tFalse], and the eliminator applied to reducible arguments.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.Introductions.Nat and .Empty (after
    LogRel-Coq at commit 9ca549d, its natRed, zeroRed and natElimRedEq),
    for the booleans of MLTTTarget.LogicalRelation.Definition.Bool.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Symmetry, .Transitivity,
    .Reduction, .Neutral, .Conversion, .Inversion,
    MLTTTarget.LogicalRelation.Introductions.Universe.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe.

Section Bool.
  Context `{GenericTypingProperties}.

  (** ** The type *)

  Theorem RedTyEq_bool {l Γ} : [|- Γ] -> [Γ ||-<l> tBool].
  Proof.
    intros wfΓ; exists (BoolRedTmEq Γ).
    unshelve eapply LRBool; [|apply RelEquiv_refl].
    constructor; apply redtywf_refl, wft_bool, wfΓ.
  Qed.

  Lemma RedTmEq_bool_inv {l Γ b b'} :
    [Γ ||-<l> b ≅ b' : tBool] -> BoolRedTmEq Γ b b'.
  Proof. intros [R [h hb]]; exact (proj1 (LogRel_bool_inv h b b') hb). Qed.

  Lemma RedTmEq_bool_intro {l Γ b b'} :
    [|- Γ] -> BoolRedTmEq Γ b b' -> [Γ ||-<l> b ≅ b' : tBool].
  Proof.
    intros wfΓ hb; destruct (RedTyEq_bool (l := l) wfΓ) as [R h].
    exists R; split; [exact h|]; exact (proj2 (LogRel_bool_inv h b b') hb).
  Qed.

  (** ** True and false *)

  Theorem RedTmEq_true {l Γ} : [|- Γ] -> [Γ ||-<l> tTrue : tBool].
  Proof.
    intros wfΓ; apply RedTmEq_bool_intro; [exact wfΓ|].
    apply (Build_BoolRedTmEq _ _ _ tTrue tTrue);
      [apply redtmwf_refl, ty_true, wfΓ|apply redtmwf_refl, ty_true, wfΓ
      |apply convtm_true, wfΓ|constructor].
  Qed.

  Theorem RedTmEq_false {l Γ} : [|- Γ] -> [Γ ||-<l> tFalse : tBool].
  Proof.
    intros wfΓ; apply RedTmEq_bool_intro; [exact wfΓ|].
    apply (Build_BoolRedTmEq _ _ _ tFalse tFalse);
      [apply redtmwf_refl, ty_false, wfΓ|apply redtmwf_refl, ty_false, wfΓ
      |apply convtm_false, wfΓ|constructor].
  Qed.

  (** ** The code *)

  Theorem RedTmEq_cBool {l Γ j} :
    [|- Γ] -> j < l -> [Γ ||-<l> cBool j : U j].
  Proof.
    intros wfΓ hj.
    pose proof (redtmwf_lifts (a := cBool j) (fun n => cBool (n + j))
      (inhabits (redtmwf_refl (ty_cBool wfΓ))) (fun n => inhabits (ty_cBool wfΓ))
      (fun n => inhabits (redtm_liftBool wfΓ))) as r.
    refine (RedTmEq_U_intro_red _ _ (fun _ => tBool) (fun _ => tBool) hj r r
      (fun _ => BoolCode) (fun _ => BoolCode) _ _ _ _).
    - intros n; constructor; apply convtm_cBool, wfΓ.
    - intros n; constructor; apply redty_elBool, wfΓ.
    - intros n; constructor; apply redty_elBool, wfΓ.
    - intros; exact (RedTyEq_bool wfΓ).
  Qed.

  (** ** The eliminator *)

  Theorem RedTmEq_boolElim {l Γ P Q ht ht' hf hf' b b'} :
    [Γ ,, tBool |- P] -> [Γ ,, tBool |- Q] -> [Γ ,, tBool |- P ≅ Q] ->
    (forall m m', [Γ ||-<l> m ≅ m' : tBool] ->
      [Γ ||-<l> P[m..] ≅ Q[m'..]]) ->
    [Γ ||-<l> ht ≅ ht' : P[tTrue..]] -> [Γ ||-<l> hf ≅ hf' : P[tFalse..]] ->
    [Γ ||-<l> b ≅ b' : tBool] ->
    [Γ ||-<l> tBoolElim P ht hf b ≅ tBoolElim Q ht' hf' b' : P[b..]].
  Proof.
    intros tyP tyQ cPQ hPQ hht hhf hbb'.
    assert (hPP : forall m m', [Γ ||-<l> m ≅ m' : tBool] ->
      [Γ ||-<l> P[m..] ≅ P[m'..]]).
    { intros m m' hm; exact (RedTyEq_trans (hPQ _ _ hm)
        (RedTyEq_sym (hPQ _ _ (RedTmEq_refl_l (RedTmEq_sym hm))))). }
    destruct (escape_RedTmEq hht) as [[tyht tyht' cht]].
    destruct (escape_RedTmEq hhf) as [[tyhf tyhf' chf]].
    assert (wfΓ : [|- Γ]) by exact (wfc_ty tyht).
    destruct (escape_RedTyEq (hPQ _ _ (RedTmEq_true wfΓ))) as [[_ _ cT]].
    destruct (escape_RedTyEq (hPQ _ _ (RedTmEq_false wfΓ))) as [[_ _ cF]].
    pose proof (ty_conv tyht' cT) as tyhtQ.
    pose proof (ty_conv tyhf' cF) as tyhfQ.
    destruct (RedTmEq_bool_inv hbb') as [nfL nfR redL redR c prop].
    pose proof (RedTmEq_bool_intro (l := l) wfΓ
      (Build_BoolRedTmEq _ _ _ nfL nfR (redtmwf_refl (tmr_wf_r redL))
        (redtmwf_refl (tmr_wf_r redR)) c prop)) as hnf.
    assert (htnf : [Γ ||-<l> b ≅ nfL : tBool]).
    { eapply RedTmEq_trans; [|exact (RedTmEq_sym hnf)].
      eapply RedTmEq_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
      apply redtm_refl, (tmr_wf_r redR). }
    destruct (escape_RedTyEq (hPQ _ _ hbb')) as [[_ _ cbb']].
    destruct (escape_RedTyEq (hPQ _ _ hnf)) as [[_ _ cnf]].
    (* It suffices to relate the eliminations of the normal forms. *)
    enough (hcore : [Γ ||-<l> tBoolElim P ht hf nfL ≅
      tBoolElim Q ht' hf' nfR : P[nfL..]]).
    { eapply RedTmEq_redSubst.
      - eapply RedTmEq_conv; [exact (hPP _ _ htnf)|exact hcore].
      - eapply redtm_boolElim; [exact tyP|exact tyht|exact tyhf|].
        exact (tmr_wf_red redL).
      - eapply redtm_conv; [eapply redtm_boolElim;
          [exact tyQ|exact tyhtQ|exact tyhfQ|exact (tmr_wf_red redR)]|].
        symmetry; exact cbb'. }
    destruct prop as [| |n n' tyn tyn' cnn'].
    (* True and false: both eliminations reduce to the branches. *)
    - eapply RedTmEq_redSubst;
        [exact hht|eapply redtm_boolElimTrue; eassumption|].
      eapply redtm_conv; [eapply redtm_boolElimTrue; eassumption|].
      symmetry; exact cT.
    - eapply RedTmEq_redSubst;
        [exact hhf|eapply redtm_boolElimFalse; eassumption|].
      eapply redtm_conv; [eapply redtm_boolElimFalse; eassumption|].
      symmetry; exact cF.
    (* Neutrals: the eliminations are neutral. *)
    - apply (RedTmEq_neu (n := tBoolElim P ht hf n)
        (n' := tBoolElim Q ht' hf' n') (RedTyEq_refl_l (hPP _ _ hnf))
        eq_refl eq_refl).
      + eapply ty_boolElim; eassumption.
      + eapply ty_conv; [eapply ty_boolElim; eassumption|].
        symmetry; exact cnf.
      + eapply convneu_boolElim; eassumption.
  Qed.

End Bool.
