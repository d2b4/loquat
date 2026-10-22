(** Subject reduction for C3: a reduction step, or a sequence of
    steps, entails judgmental equality at its type, and a step's source
    is typed there; and reduction is deterministic.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (p. 2), which states that its
    reduction is deterministic and entails judgmental equality; C2's
    [SubjectReduction.v] (CartesianGlue), C1c's with the rules of Glue,
    with the rules of the circle.

    As in the paper, a step is determined by its source alone, whatever
    the types at which two steps are taken. Two rules could apply to
    one source only for a system whose two cofibrations both hold, and
    the rule for its right branch asks that the left one fails, or for
    [unglue], whose rules off its cofibration ask that it fails.

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.Reduction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export Reduction.
Import ListNotations.

(** * Reduction entails judgmental equality *)

Lemma red_has_ty phi Gamma t t' A :
  red phi Gamma t t' A -> has_ty phi Gamma t A.
Proof.
  induction 1; try assumption.
  all: try (now apply T_conv with A).
  all: try (eapply (T_com _ _ TBool); eassumption).
  all: try (eapply T_papp; eassumption).
  - now apply T_if.
  - apply T_app with A; [now apply T_lam | assumption].
  - now apply T_app with A.
  - apply (T_fst _ _ _ B), T_pair; assumption.
  - now apply (T_fst _ _ _ B).
  - now apply T_snd with A.
  - match goal with Hw : wf_ty _ _ (TGlue ?a ?T ?f ?B) |- _ =>
      apply (T_unglue _ _ a T f B); [inversion Hw; assumption | now apply T_glue] end.
  - eapply T_unglue; eassumption.
  - eapply T_unglue; eassumption.
  - now apply T_s1ind.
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
  - eapply E_papp; [eassumption | apply Entailment.E_refl].
  - apply E_com_true; [eapply (T_com _ _ TBool); eassumption
      | assumption | now apply E_refl].
  - apply E_com_false; [eapply (T_com _ _ TBool); eassumption
      | assumption | now apply E_refl].
  - eapply (E_com _ _ TBool TBool); [eapply (T_com _ _ TBool); eassumption
      | now apply TE_refl
      | apply Entailment.E_refl | apply Entailment.E_refl
      | apply E_hyp; now left | apply E_hyp; now left | now apply E_refl
      | assumption].
  - now apply E_com_path.
  - now apply E_com_pi.
  - now apply E_com_sigma.
  - now apply E_com_glue.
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

(** * Determinism *)

(** Introductions do not reduce. *)
Lemma red_true phi Gamma v A : ~ red phi Gamma ttrue v A.
Proof. remember ttrue as s eqn:Es; induction 1; congruence. Qed.

Lemma red_false phi Gamma v A : ~ red phi Gamma tfalse v A.
Proof. remember tfalse as s eqn:Es; induction 1; congruence. Qed.

Lemma red_plam phi Gamma t v A : ~ red phi Gamma (plam t) v A.
Proof. remember (plam t) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_lam phi Gamma t v A : ~ red phi Gamma (lam t) v A.
Proof. remember (lam t) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_pair phi Gamma t u v A : ~ red phi Gamma (pair t u) v A.
Proof. remember (pair t u) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_base phi Gamma v A : ~ red phi Gamma tbase v A.
Proof. remember tbase as s eqn:Es; induction 1; congruence. Qed.

Lemma red_loop phi Gamma r v A : ~ red phi Gamma (tloop r) v A.
Proof. remember (tloop r) as s eqn:Es; induction 1; congruence. Qed.

(** A composition in the circle, Sterling and Angiuli's [fhcom], is a
    value. *)
Lemma red_com_s1 phi Gamma r r' a t u v A :
  ~ red phi Gamma (com TS1 r r' a t u) v A.
Proof. remember (com TS1 r r' a t u) as s eqn:Es; induction 1; congruence. Qed.

(** [glue] reduces only on its cofibration. *)
Lemma red_glue phi Gamma a t u v A :
  red phi Gamma (glue a t u) v A -> entails phi a.
Proof.
  remember (glue a t u) as s eqn:Es; induction 1; try discriminate Es;
    [auto | injection Es as -> _ _; assumption].
Qed.

(** Invert the second step against the shape of the source. *)
Ltac red_inv H :=
  match type of H with
  | red _ _ ?s _ _ =>
      let e := fresh "Es" in
      remember s as s0 eqn:e in H; induction H; try discriminate e;
      try (injection e; intros; subst)
  end.

(** Close a goal with a step from an introduction among its hypotheses. *)
Ltac red_value :=
  exfalso;
  match goal with
  | H : red _ _ _ _ _ |- _ =>
      solve [eapply red_true; exact H | eapply red_false; exact H
            | eapply red_plam; exact H | eapply red_lam; exact H
            | eapply red_pair; exact H | eapply red_base; exact H
            | eapply red_loop; exact H | eapply red_com_s1; exact H]
  end.

Theorem red_det phi Gamma t u A :
  red phi Gamma t u A -> forall v B, red phi Gamma t v B -> u = v.
Proof.
  induction 1; intros w B' H'; [eauto | ..].
  all: red_inv H'; auto.
  all: try solve [red_value | contradiction].
  all: try solve [exfalso; match goal with
    | H : red _ _ (glue _ _ _) _ _, Hn : ~ entails _ _ |- _ =>
        exact (Hn (red_glue _ _ _ _ _ _ _ H)) end].
  all: f_equal; eauto.
Qed.
