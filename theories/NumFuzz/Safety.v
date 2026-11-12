(** Type safety for NumFuzz: a step keeps a term's type and its
    sensitivities, a closed well-typed term is a result or steps, and a
    term steps in at most one way. The numbers, the operations and the
    rounding function are arbitrary, so this holds of the ideal and of
    the floating-point semantics alike.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2): the
    preservation lemmas, Lemma 4.15, p. 20, for the steps of Fig. 3,
    and Lemma 4.18, p. 21, for the ideal and floating-point steps of
    Definition 4.16, which round as the steps here do; here for open
    terms, with the vector of sensitivities kept, and without the
    lemmas' equality of the two derivations' semantics, which no file
    here defines. The paper states determinism of the ideal and
    floating-point semantics without proof (§4.4, after Definition
    4.16, p. 21), and progress only through its termination theorem
    (Theorem 3.5, p. 10).

    System: NumFuzz. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade.
From Loquat.Fuzz Require Sensitivity.
From Loquat.NumFuzz Require Import Syntax Typing Weakening Substitution
  Inversion.
Import ListNotations.

(** * Vectors *)

(** The vector of a substitution against that of the rule it undoes. *)
Lemma vle_subst s (h h' d : vec) :
  vle h h' -> vle (vadd d (vscale s h)) (vadd (vscale s h') d).
Proof.
  intros H y. unfold Grades.vadd. rewrite add_comm.
  apply add_mono; [apply mul_mono; [apply le_refl | apply H] | apply le_refl].
Qed.

Section Safety.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R).
Local Notation tm := (tm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).
Local Notation step := (@step R Ops op_fun rho).

(** * Preservation *)

Theorem preservation G g (e : tm) A : has_type G g e A ->
  forall e', step e e' -> has_type G g e' A.
Proof.
  induction 1; intros e' Hs;
    try (eapply T_sub; [now apply IHhas_type | assumption]);
    try (eapply T_weak; [now apply IHhas_type | assumption]);
    inversion Hs; subst.
  - (* S_beta *)
    destruct (lam_inv op_ty eps _ _ _ _ _ H1) as [B' [E Hb]].
    injection E as <- <-.
    eapply has_type_eq;
      [apply (typing_subst1 op_ty eps _ _ gone _ _ _ _ _ Hb H0 H2) |].
    intros y. unfold Grades.vadd, Grades.vscale. now rewrite mul_one_l.
  - (* S_fst *)
    destruct (wpair_inv op_ty eps _ _ _ _ _ H0) as [A' [B' [E [Hv _]]]].
    now injection E as -> ->.
  - (* S_snd *)
    destruct (wpair_inv op_ty eps _ _ _ _ _ H0) as [A' [B' [E [_ Hw]]]].
    now injection E as -> ->.
  - (* S_letpair *)
    destruct (tpair_inv op_ty eps _ _ _ _ _ H0)
      as [A' [B' [g1 [g2 [E [Hle [Hv Hw]]]]]]].
    injection E as -> ->. inversion H; subst.
    eapply T_weak;
      [exact (typing_subst2 op_ty eps _ _ _ _ _ _ _ _ _ _ _ H1 H4 H5 Hv Hw)
      | now apply vle_subst].
  - (* S_case_inl *)
    destruct (inl_inv op_ty eps _ _ _ _ H1) as [A' [B' [E Hv]]].
    injection E as -> ->. inversion H; subst.
    eapply T_weak; [exact (typing_subst1 op_ty eps _ _ _ _ _ _ _ _ H2 H5 Hv) |].
    now apply vle_subst, Grades.vle_refl.
  - (* S_case_inr *)
    destruct (inr_inv op_ty eps _ _ _ _ H1) as [A' [B' [E Hv]]].
    injection E as -> ->. inversion H; subst.
    eapply T_weak; [exact (typing_subst1 op_ty eps _ _ _ _ _ _ _ _ H3 H5 Hv) |].
    now apply vle_subst, Grades.vle_refl.
  - (* S_letbox *)
    destruct (box_inv op_ty eps _ _ _ _ _ H0) as [A' [g0 [E [Hle Hv]]]].
    injection E as -> ->. inversion H; subst.
    eapply T_weak; [exact (typing_subst1 op_ty eps _ _ _ _ _ _ _ _ H1 H3 Hv) |].
    eapply Grades.vle_trans; [| apply vle_subst, Hle].
    apply Grades.vle_eq. intros y. unfold Grades.vadd, Grades.vscale.
    now rewrite mul_assoc.
  - (* S_let *)
    eapply T_let; eauto.
  - (* S_let_result *)
    eapply T_weak;
      [exact (typing_subst1 op_ty eps _ _ _ _ _ _ _ _ H1 (result_value _ H5) H0)
      |].
    now apply vle_subst, Grades.vle_refl.
  - (* S_rnd *)
    apply T_sub with (q := gzero); [| apply le_zero].
    apply T_ret; constructor.
  - (* S_bind_ret *)
    destruct (ret_inv op_ty eps _ _ _ _ H) as [r' [A' [E [Hv Hw]]]].
    injection E as -> ->.
    apply T_sub with (q := q);
      [| rewrite add_comm; apply Substitution.le_add_r].
    eapply T_weak; [exact (typing_subst1 op_ty eps _ _ _ _ _ _ _ _ H0 Hv Hw) |].
    now apply vle_subst, Grades.vle_refl.
  - (* S_bind *)
    eapply T_bind; eauto.
  - (* S_op *)
    constructor.
Qed.

(** * Progress *)

Theorem progress g (e : tm) A : has_type [] g e A ->
  result e \/ exists e', step e e'.
Proof.
  intros H. remember (@nil ty) as G eqn:EG.
  induction H; subst G.
  - destruct x; discriminate.
  - left; constructor.
  - left; constructor.
  - left; constructor.
  - destruct (canonical op_ty eps _ _ _ H1 H) as [e ->]. eauto using S_beta.
  - left; constructor; assumption.
  - destruct (canonical op_ty eps _ _ _ H0 H) as [a [b ->]]. eauto using S_fst.
  - destruct (canonical op_ty eps _ _ _ H0 H) as [a [b ->]]. eauto using S_snd.
  - left; constructor; assumption.
  - destruct (canonical op_ty eps _ _ _ H0 H) as [a [b ->]].
    eauto using S_letpair.
  - left; constructor; assumption.
  - left; constructor; assumption.
  - destruct (canonical op_ty eps _ _ _ H1 H) as [[a ->] | [a ->]];
      eauto using S_case_inl, S_case_inr.
  - left; constructor; assumption.
  - destruct (canonical op_ty eps _ _ _ H0 H) as [a ->]. eauto using S_letbox.
  - right. destruct IHhas_type1 as [Hr | [e' He]]; [reflexivity | |];
      eauto using S_let_result, S_let.
  - auto.
  - left; constructor; assumption.
  - destruct (canonical op_ty eps _ _ _ H0 H) as [k ->]. eauto using S_rnd.
  - right. destruct IHhas_type1 as [Hr | [e' He]]; [reflexivity | |].
    + destruct (result_mon op_ty eps _ _ _ _ _ H Hr) as [w ->].
      eauto using S_bind_ret.
    + eauto using S_bind.
  - eauto using S_op.
  - auto.
Qed.

(** * Determinism *)

Lemma result_no_step (v : tm) e : result v -> ~ step v e.
Proof. intros Hr Hs. destruct Hr; inversion Hs. Qed.

Theorem step_deterministic (e e1 e2 : tm) :
  step e e1 -> step e e2 -> e1 = e2.
Proof.
  intros H. revert e2.
  induction H; intros e2 H2; inversion H2; subst; try reflexivity;
    try (exfalso; eapply result_no_step; eassumption);
    try (f_equal; auto; fail);
    try match goal with
        | Hr : step (ret _) _ |- _ => inversion Hr
        end.
Qed.

End Safety.
