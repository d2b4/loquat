(** Subject reduction for C1c: a reduction step, or a sequence of
    steps, entails judgmental equality at its type, and a step's source
    is typed there; and reduction is deterministic.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (p. 2), which states that its
    reduction is deterministic and entails judgmental equality; C1b's
    [SubjectReduction.v] with the rules of Π and Σ.

    As in the paper, a step is determined by its source alone, whatever
    the types at which two steps are taken. Two rules could apply to
    one source only for a system whose two cofibrations both hold, and
    the rule for its right branch asks that the left one fails.

    System: CartesianPiSigma. Layer: syntactic metatheory.
    Dependencies: CartesianPiSigma.Reduction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export Reduction.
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
            | eapply red_pair; exact H]
  end.

Theorem red_det phi Gamma t u A :
  red phi Gamma t u A -> forall v B, red phi Gamma t v B -> u = v.
Proof.
  induction 1; intros w B' H'; [eauto | ..].
  all: red_inv H'; auto.
  all: try solve [red_value | contradiction].
  all: f_equal; eauto.
Qed.
