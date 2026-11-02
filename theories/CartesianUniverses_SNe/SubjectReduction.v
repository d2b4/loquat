(** Subject reduction for C4-SNe: a reduction step, or a sequence of
    steps, entails judgmental equality at its type, and a step's source
    is typed there; and reduction is deterministic.

    Source: Written here, following CartesianPaths_SNe.SubjectReduction
    (C1b-SNe), which follows Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, §2 (p. 2), which states that its reduction is
    deterministic and entails judgmental equality. Codes, being values,
    have no rule of reduction.

    A step is determined by its source alone, whatever the types at
    which two steps are taken: no two rules apply to one source.

    System: CartesianUniverses_SNe. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses_SNe.Reduction.

    License: MIT. *)

From Loquat.CartesianUniverses_SNe Require Export Reduction.

(** * Reduction entails judgmental equality *)

Lemma red_has_ty Gamma t t' A : red Gamma t t' A -> has_ty Gamma t A.
Proof.
  induction 1.
  - now apply T_conv with A.
  - now apply T_if.
  - now apply T_if.
  - now apply T_if.
  - now apply T_papp with a0 a1.
  - now apply T_papp with a0 a1.
Qed.

Theorem red_tm_eq Gamma t t' A : red Gamma t t' A -> tm_eq Gamma t t' A.
Proof.
  induction 1.
  - now apply E_conv with A.
  - now apply E_if_true.
  - now apply E_if_false.
  - apply E_if; auto using TE_refl, E_refl.
  - now apply E_path_beta with a0 a1.
  - now apply E_papp with a0 a1.
Qed.

Theorem reds_tm_eq Gamma t t' A : reds Gamma t t' A -> tm_eq Gamma t t' A.
Proof.
  induction 1.
  - now apply E_refl.
  - apply E_trans with u; [now apply red_tm_eq | assumption].
Qed.

(** * Determinism *)

(** Introductions do not reduce. *)
Lemma red_true Gamma v A : ~ red Gamma ttrue v A.
Proof. remember ttrue as s eqn:Es; induction 1; congruence. Qed.

Lemma red_false Gamma v A : ~ red Gamma tfalse v A.
Proof. remember tfalse as s eqn:Es; induction 1; congruence. Qed.

Lemma red_plam Gamma t v A : ~ red Gamma (plam t) v A.
Proof. remember (plam t) as s eqn:Es; induction 1; congruence. Qed.

(** Invert the second step against the shape of the source. *)
Ltac red_inv H :=
  match type of H with
  | red _ ?s _ _ =>
      let e := fresh "Es" in
      remember s as s0 eqn:e in H; induction H; try discriminate e;
      try (injection e; intros; subst)
  end.

(** Close a goal with a step from an introduction among its hypotheses. *)
Ltac red_value :=
  exfalso;
  match goal with
  | H : red _ _ _ _ |- _ =>
      solve [eapply red_true; exact H | eapply red_false; exact H
            | eapply red_plam; exact H]
  end.

Theorem red_det Gamma t u A :
  red Gamma t u A -> forall v B, red Gamma t v B -> u = v.
Proof.
  induction 1; intros w B' H'; [eauto | ..].
  all: red_inv H'; auto.
  all: try solve [red_value].
  all: f_equal; eauto.
Qed.
