(** Subject reduction for C2-Plain: a reduction step, or a sequence of
    steps, entails judgmental equality at its type, and a step's source
    is typed there; and reduction is deterministic.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (p. 2), which states that its
    reduction is deterministic and entails judgmental equality; C2's
    [SubjectReduction.v] for the formers of the fragment.

    As in the paper, a step is determined by its source alone, whatever
    the types at which two steps are taken. Two rules could apply to
    one source only for a system whose two cofibrations both hold, and
    the rule for its right branch asks that the left one fails, or for
    [unglue], whose rules off its cofibration ask that it fails. Where
    C2's [unglue] on its cofibration is typed from the premise of its
    rule, here the Glue type is a type by presupposition
    (Presupposition.v), since [T_unglue] asks it.

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.Reduction,
    CartesianGlue_Plain.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export Reduction.
From Loquat.CartesianGlue_Plain Require Import Presupposition.
Import ListNotations.

(** * Reduction entails judgmental equality *)

Lemma red_has_ty phi Gamma t t' A :
  red phi Gamma t t' A -> has_ty phi Gamma t A.
Proof.
  induction 1; try assumption.
  - now apply T_conv with A.
  - now apply T_if.
  - apply T_unglue with T; [assumption | now apply T_glue].
  - apply T_unglue with T; [eapply has_ty_wf_ty; eassumption | assumption].
  - now apply T_unglue with T.
Qed.

Theorem red_tm_eq phi Gamma t t' A :
  red phi Gamma t t' A -> tm_eq phi Gamma t t' A.
Proof.
  induction 1.
  - now apply E_conv with A.
  - now apply E_if_true.
  - now apply E_if_false.
  - apply E_if; auto using TE_refl, E_refl.
  - now apply E_glue_face.
  - eapply E_unglue_beta; eassumption.
  - eapply E_unglue_face; eassumption.
  - match goal with Hw : wf_ty _ _ (TGlue _ _ _ _) |- _ =>
      destruct (wf_glue_inv _ _ _ _ _ _ _ Hw) as (_ & _ & Hf & Hg) end.
    eapply E_unglue; [eassumption | eapply red_has_ty; eassumption
      | apply E_hyp; now left | apply E_hyp; now left
      | now apply E_refl | now apply E_refl | eassumption].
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
      solve [eapply red_true; exact H | eapply red_false; exact H]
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
