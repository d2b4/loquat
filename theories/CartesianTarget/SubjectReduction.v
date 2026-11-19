(** Subject reduction for C5: a reduction step, or a sequence of
    steps, entails judgmental equality at its type, and a step's source
    is typed there.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (p. 2), which states that its
    reduction entails judgmental equality; C4's [SubjectReduction.v]
    (CartesianUniverses), with the rules of C5's new types.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Reduction.
From Loquat.CartesianTarget Require Import Presupposition.

(** * Reduction entails judgmental equality *)

Lemma red_has_ty phi Gamma t t' A :
  red phi Gamma t t' A -> has_ty phi Gamma t A.
Proof.
  induction 1; try assumption.
  all: try (now apply T_conv with A).
  all: try (eapply (T_com _ _ TBool); eassumption).
  all: try (eapply (T_com _ _ TNat); eassumption).
  all: try (eapply T_com; eassumption).
  all: try (eapply T_papp; eassumption).
  - now apply T_if.
  - apply T_app with A; [| assumption].
    apply T_lam; [assumption | eapply has_ty_wf_ty; eassumption | assumption].
  - now apply T_app with A.
  - apply (T_fst _ _ _ B), T_pair; assumption.
  - now apply (T_fst _ _ _ B).
  - now apply T_snd with A.
  - match goal with Hw : wf_ty _ _ (TGlue ?a ?T ?f ?B) |- _ =>
      apply (T_unglue _ _ a T f B); [exact Hw | inversion Hw; assumption | now apply T_glue] end.
  - eapply T_unglue; [| eassumption | eassumption]; eapply has_ty_wf_ty; eassumption.
  - eapply T_unglue; [| eassumption | eassumption]; eapply has_ty_wf_ty; eassumption.
  - now apply T_s1ind.
  - now apply T_natrec.
  - now apply T_emptyrec.
  - apply (T_sumrec _ _ A B); try assumption; now apply T_inl.
  - apply (T_sumrec _ _ A B); try assumption; now apply T_inr.
  - now apply (T_sumrec _ _ A B).
  - apply (T_idJ _ _ A a0 a1); try assumption; now apply (T_idpair _ _ A a0 a1).
  - apply (T_idJ _ _ A a0 a1); try assumption; eapply has_ty_wf_ty; eassumption.
  - now apply T_clift, T_cU.
  - now apply T_clift, T_cbool.
  - now apply T_clift, T_cs1.
  - now apply T_clift, T_cpi.
  - now apply T_clift, T_csigma.
  - now apply T_clift, T_cpath.
  - now apply T_clift, T_cglue.
  - now apply T_clift, T_cnat.
  - now apply T_clift, T_cempty.
  - now apply T_clift, T_cunit.
  - now apply T_clift, T_csum.
  - now apply T_clift, T_cid.
  - now apply T_clift.
Qed.

Theorem red_tm_eq phi Gamma t t' A :
  red phi Gamma t t' A -> tm_eq phi Gamma t t' A.
Proof.
  induction 1.
  - now apply E_conv with A.
  - now apply E_if_true.
  - now apply E_if_false.
  - apply E_if; auto using TE_refl, E_refl.
  - now apply E_app_beta with A.
  - eapply E_app; [eassumption | now apply E_refl].
  - now apply (E_fst_beta _ _ A B).
  - now apply (E_snd_beta _ _ A B).
  - now apply (E_fst _ _ A B).
  - now apply E_snd with A.
  - now apply E_path_beta with a0 a1.
  - eapply E_papp; [eassumption | apply CartesianInterval_Conj.Entailment.E_refl].
  - apply E_com_true; [eapply (T_com _ _ TBool); eassumption
      | assumption | now apply E_refl].
  - apply E_com_false; [eapply (T_com _ _ TBool); eassumption
      | assumption | now apply E_refl].
  - eapply (E_com _ _ TBool TBool); [eapply (T_com _ _ TBool); eassumption
      | now apply TE_refl
      | apply CartesianInterval_Conj.Entailment.E_refl | apply CartesianInterval_Conj.Entailment.E_refl
      | apply E_hyp; now left | apply E_hyp; now left | now apply E_refl
      | assumption].
  - now apply E_com_path.
  - now apply E_com_pi.
  - now apply E_com_sigma.
  - now apply E_com_glue.
  - now apply E_com_U.
  - apply E_com_zero; [eapply (T_com _ _ TNat); eassumption
      | assumption | now apply E_refl].
  - apply E_com_succ; try assumption; now apply E_refl.
  - eapply (E_com _ _ TNat TNat); [eapply (T_com _ _ TNat); eassumption
      | now apply TE_refl
      | apply CartesianInterval_Conj.Entailment.E_refl | apply CartesianInterval_Conj.Entailment.E_refl
      | apply E_hyp; now left | apply E_hyp; now left | now apply E_refl
      | assumption].
  - now apply E_unit_eta.
  - apply E_com_inl; try assumption; now apply E_refl.
  - apply E_com_inr; try assumption; now apply E_refl.
  - eapply (E_com _ _ (TSum A B) (TSum A B)); [eapply T_com; eassumption
      | now apply TE_refl
      | apply CartesianInterval_Conj.Entailment.E_refl | apply CartesianInterval_Conj.Entailment.E_refl
      | apply E_hyp; now left | apply E_hyp; now left | now apply E_refl
      | assumption].
  - apply E_com_id; try assumption; now apply E_refl.
  - eapply (E_com _ _ (TId A a0 a1) (TId A a0 a1)); [eapply T_com; eassumption
      | now apply TE_refl
      | apply CartesianInterval_Conj.Entailment.E_refl | apply CartesianInterval_Conj.Entailment.E_refl
      | apply E_hyp; now left | apply E_hyp; now left | now apply E_refl
      | assumption].
  - now apply E_glue_face.
  - eapply E_unglue_beta; eassumption.
  - eapply E_unglue_face; eassumption.
  - eapply E_unglue; [eapply red_has_ty; eassumption | apply E_hyp; now left
      | apply E_hyp; now left | now apply E_refl | eassumption].
  - now apply E_s1ind_base.
  - now apply E_s1ind_loop.
  - now apply E_s1ind_com.
  - apply E_s1ind; [apply T_s1ind; auto; eapply red_has_ty; eassumption
      | now apply TE_refl | now apply E_refl | now apply E_refl | assumption].
  - now apply E_natrec_zero.
  - now apply E_natrec_succ.
  - apply E_natrec; auto using TE_refl, E_refl.
  - apply E_emptyrec; auto using TE_refl.
  - eapply E_sumrec_inl; eassumption.
  - eapply E_sumrec_inr; eassumption.
  - eapply E_sumrec; eauto using TE_refl, E_refl.
  - eapply E_idJ_pair; eassumption.
  - eapply E_idJ; eauto using TE_refl, E_refl.
  - now apply E_lift_U.
  - now apply E_lift_bool.
  - now apply E_lift_s1.
  - now apply E_lift_pi.
  - now apply E_lift_sigma.
  - now apply E_lift_path.
  - now apply E_lift_glue.
  - now apply E_lift_nat.
  - now apply E_lift_empty.
  - now apply E_lift_unit.
  - now apply E_lift_sum.
  - now apply E_lift_id.
  - now apply E_clift.
  - now apply E_split_l.
  - now apply E_split_r.
Qed.

Theorem reds_tm_eq phi Gamma t t' A :
  reds phi Gamma t t' A -> tm_eq phi Gamma t t' A.
Proof.
  induction 1.
  - now apply E_refl.
  - apply E_trans with u; [now apply red_tm_eq | assumption].
Qed.
