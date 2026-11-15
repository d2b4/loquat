(** Reducible empty type of D5: the type and its code, and the
    eliminator applied to reducible arguments.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Empty.v at commit 9ca549d, its
    emptyRed, emptyTermRed and emptyElimRedEq.
    The eliminator's proof is LibLogRel.LogRelIntroEmptyProp's, at
    this system's relation.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Empty,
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
  Universe.
From Loquat.LibLogRel Require LogRelIntroEmptyProp.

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
    exact (LogRelIntroEmptyProp.RedTmEq_emptyElim_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ h => escape_RedTmEq h) (fun _ _ _ _ h => escape_RedTyEq h)
      (fun _ _ _ _ h => RedTyEq_sym h) (fun _ _ _ _ _ h h' => RedTyEq_trans h h')
      (fun _ _ _ _ h => RedTyEq_refl_l h) (fun _ _ _ _ _ h => RedTmEq_sym h)
      (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h') (fun _ _ _ _ _ h => RedTmEq_refl_l h)
      (fun _ _ _ _ _ _ h h' => RedTmEq_conv h h')
      (fun _ _ _ _ _ _ _ h r r' => RedTmEq_redSubst h r r')
      (fun _ _ _ _ _ h e e' t t' c => RedTmEq_neu h e e' t t' c)
      (fun _ _ _ _ h => RedTmEq_empty_inv h) (fun _ _ _ _ w h => RedTmEq_empty_intro w h)
      (fun _ _ => eq_refl)).
  Qed.

End Empty.
