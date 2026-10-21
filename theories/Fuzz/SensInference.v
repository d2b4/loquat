(** Sensitivity inference for Fuzz: the least sensitivity vector of a
    term, with a side condition at each binder. A term is at most
    [g]-sensitive exactly when its side conditions hold and its
    inferred vector is below [g], so sensitivity is decided by
    comparing grades.

    Source: Written here, following the usage inference [⌈ t ⌉] of
    `graded-type-theory` (Abel, Danielsson and Eriksson, A Graded Modal
    Dependent Type Theory with a Universe and Erasure, Formalized, ICFP
    2023), as in `Graded/UsageInference.v`. Sensitivities are ordered
    the other way from Graded's grades: a term may always be counted as
    more sensitive, so the inferred vector is the least one.

    System: Fuzz. Layer: algorithms.
    Dependencies: LibGrades.Grades, Fuzz.Grade, Fuzz.Syntax, Fuzz.Typing,
    Fuzz.Sensitivity, Fuzz.Metric, Stdlib.

    License: MIT. *)

From Stdlib Require Import Qcanon List Bool Arith Lia.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade Syntax Typing Sensitivity Metric.
Local Open Scope nat_scope.

Implicit Types (G : ctx) (t u : tm) (g d : vec) (A : ty).

(** * Deciding the order *)

Definition gle_dec (r s : grade) : {gle r s} + {~ gle r s}.
Proof.
  destruct r as [a|], s as [b|]; cbn [gle].
  - destruct (Qclt_le_dec (nval b) (nval a)) as [H | H]; [right | left].
    + intros H'. exact (Qcle_not_lt _ _ H' H).
    + exact H.
  - left; exact I.
  - right; intros [].
  - left; exact I.
Defined. (* computes: a decider, run by reduction *)

Definition le_b (r s : grade) : bool := if gle_dec r s then true else false.

Lemma le_b_spec r s : le_b r s = true <-> gle r s.
Proof.
  unfold le_b. destruct (gle_dec r s); split; intros H;
    [assumption | reflexivity | discriminate | contradiction].
Qed.

(** * Inference *)

(** [uvec t] is the least sensitivity vector of [t]; a binder drops its
    variables from the vector. *)
Fixpoint uvec t : vec :=
  match t with
  | var x => vunit x
  | lam _ t => vtail (uvec t)
  | app t u | pair t u | add t u => vadd (uvec t) (uvec u)
  | letpair t u => vadd (uvec t) (vtail (vtail (uvec u)))
  | box s t => vscale s (uvec t)
  | letbox _ t u => vadd (uvec t) (vtail (uvec u))
  | const _ => vzero
  end.

(** [uok t]: at each binder, the body is at most as sensitive in the
    bound variable as the binder allows. *)
Fixpoint uok t : bool :=
  match t with
  | var _ | const _ => true
  | lam _ t => le_b (uvec t 0) gone && uok t
  | app t u | pair t u | add t u => uok t && uok u
  | letpair t u =>
      uok t && le_b (uvec u 0) gone && le_b (uvec u 1) gone && uok u
  | box _ t => uok t
  | letbox s t u => uok t && le_b (uvec u 0) s && uok u
  end.

Lemma uok_sens t : uok t = true -> sens (uvec t) t.
Proof.
  induction t as [x | A t IH | t IHt u IHu | t IHt u IHu | t IHt u IHu
                 | s t IH | s t IHt u IHu | q | t IHt u IHu];
    simpl; intros H; rewrite ?andb_true_iff in H.
  - constructor.
  - destruct H as [H1 H2]. apply le_b_spec in H1. constructor.
    eapply Sn_sub; [apply IH, H2 |]. intros [|y]; [exact H1 | apply le_refl].
  - destruct H. constructor; auto.
  - destruct H. constructor; auto.
  - destruct H as [[[H1 H2] H3] H4].
    apply le_b_spec in H2, H3. constructor; [now apply IHt |].
    eapply Sn_sub; [apply IHu, H4 |].
    intros [|[|y]]; [exact H2 | exact H3 | apply le_refl].
  - constructor; auto.
  - destruct H as [[H1 H2] H3]. apply le_b_spec in H2.
    constructor; [now apply IHt |].
    eapply Sn_sub; [apply IHu, H3 |]. intros [|y]; [exact H2 | apply le_refl].
  - constructor.
  - destruct H. constructor; auto.
Qed.

Lemma sens_uok g t : sens g t -> uok t = true /\ vle (uvec t) g.
Proof.
  induction 1 as [x | A t g Ht [Ho Hle] | t u g d Ht [Ho1 Hle1] Hu [Ho2 Hle2]
                 | t u g d Ht [Ho1 Hle1] Hu [Ho2 Hle2]
                 | t u g d Ht [Ho1 Hle1] Hu [Ho2 Hle2]
                 | s t g Ht [Ho Hle]
                 | s t u g d Ht [Ho1 Hle1] Hu [Ho2 Hle2] | q
                 | t u g d Ht [Ho1 Hle1] Hu [Ho2 Hle2]
                 | g d t Ht [Ho Hle] Hgd]; simpl.
  - split; [reflexivity | apply Grades.vle_refl].
  - assert (E : le_b (uvec t 0) gone = true) by apply le_b_spec, (Hle 0).
    rewrite E, Ho. split; [reflexivity |]. intros y. apply (Hle (S y)).
  - rewrite Ho1, Ho2. split; [reflexivity |].
    intros y. apply add_mono; [apply Hle1 | apply Hle2].
  - rewrite Ho1, Ho2. split; [reflexivity |].
    intros y. apply add_mono; [apply Hle1 | apply Hle2].
  - assert (E0 : le_b (uvec u 0) gone = true) by apply le_b_spec, (Hle2 0).
    assert (E1 : le_b (uvec u 1) gone = true) by apply le_b_spec, (Hle2 1).
    rewrite Ho1, E0, E1, Ho2. split; [reflexivity |].
    intros y. apply add_mono; [apply Hle1 | apply (Hle2 (S (S y)))].
  - split; [exact Ho |]. intros y.
    apply mul_mono; [apply le_refl | apply Hle].
  - assert (E : le_b (uvec u 0) s = true) by apply le_b_spec, (Hle2 0).
    rewrite Ho1, E, Ho2. split; [reflexivity |].
    intros y. apply add_mono; [apply Hle1 | apply (Hle2 (S y))].
  - split; [reflexivity | apply Grades.vle_refl].
  - rewrite Ho1, Ho2. split; [reflexivity |].
    intros y. apply add_mono; [apply Hle1 | apply Hle2].
  - split; [exact Ho | eapply Grades.vle_trans; eauto].
Qed.

Theorem sens_inference g t : sens g t <-> uok t = true /\ vle (uvec t) g.
Proof.
  split; [apply sens_uok |]. intros [Ho Hle].
  eapply Sn_sub; [apply uok_sens, Ho | exact Hle].
Qed.

(** A term typed in [G] is insensitive to every variable outside [G]. *)
Lemma uvec_scoped G t A :
  has_type G t A -> forall y, length G <= y -> uvec t y = gzero.
Proof.
  induction 1; intros y Hy; simpl; unfold vadd, vscale, vtail.
  - unfold vunit. destruct (Nat.eqb_spec y x); [| reflexivity].
    subst. assert (Hx' : nth_error G x <> None) by congruence.
    apply nth_error_Some in Hx'. lia.
  - apply IHhas_type. simpl. lia.
  - rewrite IHhas_type1, IHhas_type2 by exact Hy. apply add_zero_l.
  - rewrite IHhas_type1, IHhas_type2 by exact Hy. apply add_zero_l.
  - rewrite IHhas_type1, IHhas_type2 by (simpl; lia). apply add_zero_l.
  - rewrite IHhas_type by exact Hy. apply mul_zero_r.
  - rewrite IHhas_type1, IHhas_type2 by (simpl; lia). apply add_zero_l.
  - reflexivity.
  - rewrite IHhas_type1, IHhas_type2 by exact Hy. apply add_zero_l.
Qed.
