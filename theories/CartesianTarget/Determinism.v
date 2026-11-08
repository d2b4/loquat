(** Determinism of C5's reduction: a step is determined by its source
    alone, whatever the types at which two steps are taken.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (p. 2), which states that its
    reduction is deterministic; the second part of C4's
    [SubjectReduction.v] (CartesianUniverses), with the rules of C5's
    new types.

    As in C4, where two rules' left sides could overlap, one needs its
    scrutinee to reduce and the other its scrutinee in a head form that
    does not; the rules of a system ask that a branch's cofibration
    holds and the left one fails, and [unglue]'s off its cofibration
    that it fails. The rules of [com] that read their tube and base
    name those parts in the source, so they leave no choice.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Reduction.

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

Lemma red_zero phi Gamma v A : ~ red phi Gamma tzero v A.
Proof. remember tzero as s eqn:Es; induction 1; congruence. Qed.

Lemma red_succ phi Gamma t v A : ~ red phi Gamma (tsucc t) v A.
Proof. remember (tsucc t) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_star phi Gamma v A : ~ red phi Gamma tstar v A.
Proof. remember tstar as s eqn:Es; induction 1; congruence. Qed.

Lemma red_inl phi Gamma t v A : ~ red phi Gamma (tinl t) v A.
Proof. remember (tinl t) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_inr phi Gamma t v A : ~ red phi Gamma (tinr t) v A.
Proof. remember (tinr t) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_idpair phi Gamma a t v A : ~ red phi Gamma (idpair a t) v A.
Proof. remember (idpair a t) as s eqn:Es; induction 1; congruence. Qed.

(** Codes do not reduce. *)
Lemma red_cU phi Gamma l j v A : ~ red phi Gamma (cU l j) v A.
Proof. remember (cU l j) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cbool phi Gamma l v A : ~ red phi Gamma (cbool l) v A.
Proof. remember (cbool l) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cs1 phi Gamma l v A : ~ red phi Gamma (cs1 l) v A.
Proof. remember (cs1 l) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cpi phi Gamma a b v A : ~ red phi Gamma (cpi a b) v A.
Proof. remember (cpi a b) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_csigma phi Gamma a b v A : ~ red phi Gamma (csigma a b) v A.
Proof. remember (csigma a b) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cpath phi Gamma a a0 a1 v A : ~ red phi Gamma (cpath a a0 a1) v A.
Proof. remember (cpath a a0 a1) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cglue phi Gamma c t f b v A : ~ red phi Gamma (cglue c t f b) v A.
Proof. remember (cglue c t f b) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cnat phi Gamma l v A : ~ red phi Gamma (cnat l) v A.
Proof. remember (cnat l) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cempty phi Gamma l v A : ~ red phi Gamma (cempty l) v A.
Proof. remember (cempty l) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cunit phi Gamma l v A : ~ red phi Gamma (cunit l) v A.
Proof. remember (cunit l) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_csum phi Gamma a b v A : ~ red phi Gamma (csum a b) v A.
Proof. remember (csum a b) as s eqn:Es; induction 1; congruence. Qed.

Lemma red_cid phi Gamma a a0 a1 v A : ~ red phi Gamma (cid a a0 a1) v A.
Proof. remember (cid a a0 a1) as s eqn:Es; induction 1; congruence. Qed.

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
            | eapply red_loop; exact H | eapply red_com_s1; exact H
            | eapply red_cU; exact H | eapply red_cbool; exact H
            | eapply red_cs1; exact H | eapply red_cpi; exact H
            | eapply red_csigma; exact H | eapply red_cpath; exact H
            | eapply red_cglue; exact H
            | eapply red_zero; exact H
            | eapply red_succ; exact H
            | eapply red_star; exact H
            | eapply red_inl; exact H
            | eapply red_inr; exact H
            | eapply red_idpair; exact H
            | eapply red_cnat; exact H
            | eapply red_cempty; exact H
            | eapply red_cunit; exact H
            | eapply red_csum; exact H
            | eapply red_cid; exact H]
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
