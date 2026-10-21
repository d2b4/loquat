(** Reducible empty type of D5: the type and its code, and the
    eliminator applied to reducible arguments.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Empty.v at commit 9ca549d, its
    emptyRed, emptyTermRed and emptyElimRedEq.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Empty,
    unchanged but for its imports, which give D5's terms and
    judgments.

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

Section Empty.
  Context `{GenericTypingProperties}.

  (** ** The type *)

  Theorem RedTyEq_empty {l Γ} : [|- Γ] -> [Γ ||-<l> tEmpty].
  Proof.
    intros wfΓ; exists (EmptyRedTmEq Γ).
    unshelve eapply LREmpty; [|apply RelEquiv_refl].
    constructor; apply redtywf_refl, wft_empty, wfΓ.
  Qed.

  Lemma RedTmEq_empty_inv {l Γ e e'} :
    [Γ ||-<l> e ≅ e' : tEmpty] -> EmptyRedTmEq Γ e e'.
  Proof. intros [R [h he]]; exact (proj1 (LogRel_empty_inv h e e') he). Qed.

  Lemma RedTmEq_empty_intro {l Γ e e'} :
    [|- Γ] -> EmptyRedTmEq Γ e e' -> [Γ ||-<l> e ≅ e' : tEmpty].
  Proof.
    intros wfΓ he; destruct (RedTyEq_empty (l := l) wfΓ) as [R h].
    exists R; split; [exact h|]; exact (proj2 (LogRel_empty_inv h e e') he).
  Qed.

  (** ** The code *)

  Theorem RedTmEq_cEmpty {l Γ j} :
    [|- Γ] -> j < l -> [Γ ||-<l> cEmpty j : U j].
  Proof.
    intros wfΓ hj.
    pose proof (redtmwf_lifts (a := cEmpty j) (fun n => cEmpty (n + j))
      (inhabits (redtmwf_refl (ty_cEmpty wfΓ))) (fun n => inhabits (ty_cEmpty wfΓ))
      (fun n => inhabits (redtm_liftEmpty wfΓ))) as r.
    refine (RedTmEq_U_intro_red _ _ (fun _ => tEmpty) (fun _ => tEmpty) hj r r
      (fun _ => EmptyCode) (fun _ => EmptyCode) _ _ _ _).
    - intros n; constructor; apply convtm_cEmpty, wfΓ.
    - intros n; constructor; apply redty_elEmpty, wfΓ.
    - intros n; constructor; apply redty_elEmpty, wfΓ.
    - intros; exact (RedTyEq_empty wfΓ).
  Qed.

  (** ** The eliminator *)

  Theorem RedTmEq_emptyElim {l Γ P Q e e'} :
    [Γ ,, tEmpty |- P] -> [Γ ,, tEmpty |- Q] -> [Γ ,, tEmpty |- P ≅ Q] ->
    (forall m m', [Γ ||-<l> m ≅ m' : tEmpty] ->
      [Γ ||-<l> P[m..] ≅ Q[m'..]]) ->
    [Γ ||-<l> e ≅ e' : tEmpty] ->
    [Γ ||-<l> tEmptyElim P e ≅ tEmptyElim Q e' : P[e..]].
  Proof.
    intros tyP tyQ cPQ hPQ hee'.
    assert (hPP : forall m m', [Γ ||-<l> m ≅ m' : tEmpty] ->
      [Γ ||-<l> P[m..] ≅ P[m'..]]).
    { intros m m' hm; exact (RedTyEq_trans (hPQ _ _ hm)
        (RedTyEq_sym (hPQ _ _ (RedTmEq_refl_l (RedTmEq_sym hm))))). }
    destruct (escape_RedTmEq hee') as [[tye _ _]].
    assert (wfΓ : [|- Γ]) by exact (wfc_ty tye).
    destruct (RedTmEq_empty_inv hee') as [nfL nfR redL redR tyL tyR c].
    pose proof (RedTmEq_empty_intro (l := l) wfΓ
      (Build_EmptyRedTmEq _ _ _ nfL nfR (redtmwf_refl tyL) (redtmwf_refl tyR)
        tyL tyR c)) as hnf.
    assert (htnf : [Γ ||-<l> e ≅ nfL : tEmpty]).
    { eapply RedTmEq_trans; [|exact (RedTmEq_sym hnf)].
      eapply RedTmEq_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
      apply redtm_refl, tyR. }
    destruct (escape_RedTyEq (hPQ _ _ hee')) as [[_ _ cee']].
    destruct (escape_RedTyEq (hPQ _ _ hnf)) as [[_ _ cnf]].
    eapply RedTmEq_redSubst.
    - eapply RedTmEq_conv; [exact (hPP _ _ htnf)|].
      apply (RedTmEq_neu (n := tEmptyElim P nfL) (n' := tEmptyElim Q nfR)
        (RedTyEq_refl_l (hPP _ _ hnf)) eq_refl eq_refl).
      + eapply ty_emptyElim; eassumption.
      + eapply ty_conv; [eapply ty_emptyElim; eassumption|].
        symmetry; exact cnf.
      + eapply convneu_emptyElim; eassumption.
    - eapply redtm_emptyelim; [exact tyP|exact (tmr_wf_red redL)].
    - eapply redtm_conv; [eapply redtm_emptyelim; [exact tyQ|]|].
      + exact (tmr_wf_red redR).
      + symmetry; exact cee'.
  Qed.

End Empty.
