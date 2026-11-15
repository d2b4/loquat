(** Reducible unit type of D5: the type and its code, [tTt], and η,
    by which any two reducible terms of the unit type are reducibly
    equal.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.Introductions.Empty and .Nat (after
    LogRel-Coq at commit 9ca549d, its emptyRed and natRed), for the
    unit type of MLTTTarget.LogicalRelation.Definition.Unit.
    The code's proof ([RedTmEq_cUnit]) is LibLogRel's
    LogRelIntroConstCodeProp.v.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Reduction
  Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe.
From Loquat.LibLogRel Require LogRelIntroConstCodeProp.

Section Unit.
  Context `{GenericTypingProperties}.

  (** ** The type *)

  Theorem RedTyEq_unit {l Γ} : [|- Γ] -> [Γ ||-<l> tUnit].
  Proof.
    intros wfΓ; exists (UnitRedTmEq Γ).
    unshelve eapply LRUnit; [|apply RelEquiv_refl].
    constructor; apply redtywf_refl, wft_unit, wfΓ.
  Qed.

  Lemma RedTmEq_unit_inv {l Γ t u} :
    [Γ ||-<l> t ≅ u : tUnit] -> UnitRedTmEq Γ t u.
  Proof. intros [R [h ht]]; exact (proj1 (LogRel_unit_inv h t u) ht). Qed.

  Lemma RedTmEq_unit_intro {l Γ t u} :
    [|- Γ] -> UnitRedTmEq Γ t u -> [Γ ||-<l> t ≅ u : tUnit].
  Proof.
    intros wfΓ ht; destruct (RedTyEq_unit (l := l) wfΓ) as [R h].
    exists R; split; [exact h|]; exact (proj2 (LogRel_unit_inv h t u) ht).
  Qed.

  (** ** The unit and η *)

  Theorem RedTmEq_tt {l Γ} : [|- Γ] -> [Γ ||-<l> tTt : tUnit].
  Proof.
    intros wfΓ; apply RedTmEq_unit_intro; [exact wfΓ|].
    apply (Build_UnitRedTmEq _ _ _ tTt tTt);
      [apply redtmwf_refl, ty_tt, wfΓ|apply redtmwf_refl, ty_tt, wfΓ
      |constructor|constructor].
  Qed.

  (** Each side of the relation reduces on its own, so two reducible
      terms of the unit type are reducibly equal. *)
  Theorem RedTmEq_unit_eta {l Γ t u} :
    [Γ ||-<l> t : tUnit] -> [Γ ||-<l> u : tUnit] ->
    [Γ ||-<l> t ≅ u : tUnit].
  Proof.
    intros ht hu.
    destruct (escape_RedTmEq ht) as [[tyt _ _]].
    destruct (RedTmEq_unit_inv ht) as [nt _ redt _ unitt _].
    destruct (RedTmEq_unit_inv hu) as [nu _ redu _ unitu _].
    apply RedTmEq_unit_intro; [exact (wfc_ty tyt)|].
    exact (Build_UnitRedTmEq _ _ _ nt nu redt redu unitt unitu).
  Qed.

  (** ** The code *)

  Theorem RedTmEq_cUnit {l Γ j} :
    [|- Γ] -> j < l -> [Γ ||-<l> cUnit j : U j].
  Proof.
    intros wfΓ hj.
    exact (LogRelIntroConstCodeProp.RedTmEq_cConst_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ hj c r => RedTmEq_U_intro hj c r)
      (fun _ _ _ _ _ _ h hA hB => RedTyEq_redSubst h hA hB)
      (fun _ _ _ _ h => redty_el h) (fun _ _ _ _ h => redtm_lift h)
      cUnit tUnit hj (fun _ => ty_cUnit wfΓ) (fun _ => redtm_liftUnit wfΓ) (fun _ => UnitCode)
      (fun _ => convtm_cUnit wfΓ) (fun _ => redty_elUnit wfΓ) (RedTyEq_unit wfΓ)).
  Qed.

End Unit.
