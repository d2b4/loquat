(** The sensitivity judgment of Fuzz: [sens g t] holds when [t] is at
    most [g x]-sensitive in each variable [x]. It is separate from
    typing, and its generation lemmas invert it through the
    subsumption rule. Its vectors are those of `LibGrades/Grades.v`, at
    the semiring of sensitivities defined here.

    Source: Written here, following the sensitivity annotations on the
    contexts in the typing rules of Reed and Pierce (Distance Makes the
    Types Grow Stronger, ICFP 2010, author's copy), Fig. 2 (p. 5),
    stated as a judgment over vectors as in `Graded/Usage.v`, after the
    usage relation of `graded-type-theory` (Abel, Danielsson and
    Eriksson, ICFP 2023). Their weakening (Lemma 6.1, p. 10) is the
    rule [Sn_sub] here. The eliminations differ: the paper's ⊗E and !E
    choose a factor [r], scaling the eliminated term's context by [r]
    and the bound variables' annotations by [r] (or [r s]); here [r] is
    1, so the body is at most 1-sensitive in each component of a pair
    and [s]-sensitive in a box's contents.

    System: Fuzz. Layer: specification.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade Syntax.

(** * The semiring of sensitivities *)

(** Sensitivities are a preordered semiring of `LibGrades/Grades.v`.
    The instance's operations are those of `Fuzz/Grade.v`, so that the
    vectors below unfold to them. *)
Definition sensitivities : Grades.semiring := {|
  Grades.gr := grade; Grades.gzero := gzero; Grades.gone := gone;
  Grades.gadd := gadd; Grades.gmul := gmul; Grades.gle := gle;
  Grades.add_assoc := add_assoc; Grades.add_comm := add_comm;
  Grades.add_zero_l := add_zero_l; Grades.mul_assoc := mul_assoc;
  Grades.mul_one_l := mul_one_l; Grades.mul_one_r := mul_one_r;
  Grades.mul_zero_l := mul_zero_l; Grades.mul_zero_r := mul_zero_r;
  Grades.mul_add_l := fun a b c => mul_add_l b c a;
  Grades.mul_add_r := mul_add_r;
  Grades.le_refl := le_refl; Grades.le_trans := le_trans;
  Grades.add_mono := add_mono; Grades.mul_mono := mul_mono
|}.

(** * Sensitivity vectors *)

(** A vector gives a sensitivity to every de Bruijn index; indices
    outside a context get [gzero]. The vectors are those of
    `LibGrades/Grades.v`, at the semiring of sensitivities. *)
Notation vec := (@Grades.vec sensitivities).
Notation vzero := (@Grades.vzero sensitivities).
Notation vunit := (@Grades.vunit sensitivities).
Notation vadd := (@Grades.vadd sensitivities).
Notation vscale := (@Grades.vscale sensitivities).
Notation vcons := (@Grades.vcons sensitivities).
Notation vtail := (@Grades.vtail sensitivities).
Notation vof := (@Grades.vof sensitivities).
Notation vle := (@Grades.vle sensitivities).

(** * The judgment *)

(** A variable is 1-sensitive in itself. A function is 1-sensitive in
    its argument; pairs and sums of numbers add sensitivities; a box
    [box s t] scales what [t] is sensitive to by [s], and [letbox s t u]
    binds the contents of the box at sensitivity [s]. [Sn_sub] lets a
    term be counted as more sensitive than it is. *)
Inductive sens : vec -> tm -> Prop :=
| Sn_var x : sens (vunit x) (var x)
| Sn_lam A t g : sens (vcons gone g) t -> sens g (lam A t)
| Sn_app t u g d : sens g t -> sens d u -> sens (vadd g d) (app t u)
| Sn_pair t u g d : sens g t -> sens d u -> sens (vadd g d) (pair t u)
| Sn_letpair t u g d :
    sens g t -> sens (vcons gone (vcons gone d)) u ->
    sens (vadd g d) (letpair t u)
| Sn_box s t g : sens g t -> sens (vscale s g) (box s t)
| Sn_letbox s t u g d :
    sens g t -> sens (vcons s d) u -> sens (vadd g d) (letbox s t u)
| Sn_const q : sens vzero (const q)
| Sn_add t u g d : sens g t -> sens d u -> sens (vadd g d) (add t u)
| Sn_sub g d t : sens d t -> vle d g -> sens g t.

(** * Generation lemmas *)

(** Each lemma inverts the matching rule, through any number of
    subsumptions. *)
Ltac gen_inv1 :=
  match goal with |- sens _ ?t0 -> _ =>
    intros Hs; remember t0 as s0 eqn:Es; revert Es;
    induction Hs; intros Es; inversion Es; subst
  end.

Lemma sens_var_inv g x : sens g (var x) -> vle (vunit x) g.
Proof. gen_inv1; eauto using Grades.vle_refl, Grades.vle_trans. Qed.

Lemma sens_lam_inv g A t :
  sens g (lam A t) -> exists g', vle g' g /\ sens (vcons gone g') t.
Proof.
  gen_inv1; [eauto using Grades.vle_refl |].
  match goal with IH : _ = _ -> _ |- _ =>
    destruct (IH eq_refl) as [g' [? ?]] end.
  eauto using Grades.vle_trans.
Qed.

Lemma sens_app_inv g t u : sens g (app t u) ->
  exists g1 g2, vle (vadd g1 g2) g /\ sens g1 t /\ sens g2 u.
Proof.
  gen_inv1; [eauto 7 using Grades.vle_refl |].
  match goal with IH : _ = _ -> _ |- _ =>
    destruct (IH eq_refl) as [g1 [g2 [? [? ?]]]] end.
  eauto 7 using Grades.vle_trans.
Qed.

Lemma sens_pair_inv g t u : sens g (pair t u) ->
  exists g1 g2, vle (vadd g1 g2) g /\ sens g1 t /\ sens g2 u.
Proof.
  gen_inv1; [eauto 7 using Grades.vle_refl |].
  match goal with IH : _ = _ -> _ |- _ =>
    destruct (IH eq_refl) as [g1 [g2 [? [? ?]]]] end.
  eauto 7 using Grades.vle_trans.
Qed.

Lemma sens_letpair_inv g t u : sens g (letpair t u) ->
  exists g1 g2, vle (vadd g1 g2) g /\ sens g1 t /\
    sens (vcons gone (vcons gone g2)) u.
Proof.
  gen_inv1; [eauto 7 using Grades.vle_refl |].
  match goal with IH : _ = _ -> _ |- _ =>
    destruct (IH eq_refl) as [g1 [g2 [? [? ?]]]] end.
  eauto 7 using Grades.vle_trans.
Qed.

Lemma sens_box_inv g s t :
  sens g (box s t) -> exists g', vle (vscale s g') g /\ sens g' t.
Proof.
  gen_inv1; [eauto using Grades.vle_refl |].
  match goal with IH : _ = _ -> _ |- _ =>
    destruct (IH eq_refl) as [g' [? ?]] end.
  eauto using Grades.vle_trans.
Qed.

Lemma sens_letbox_inv g s t u : sens g (letbox s t u) ->
  exists g1 g2, vle (vadd g1 g2) g /\ sens g1 t /\ sens (vcons s g2) u.
Proof.
  gen_inv1; [eauto 7 using Grades.vle_refl |].
  match goal with IH : _ = _ -> _ |- _ =>
    destruct (IH eq_refl) as [g1 [g2 [? [? ?]]]] end.
  eauto 7 using Grades.vle_trans.
Qed.

Lemma sens_add_inv g t u : sens g (add t u) ->
  exists g1 g2, vle (vadd g1 g2) g /\ sens g1 t /\ sens g2 u.
Proof.
  gen_inv1; [eauto 7 using Grades.vle_refl |].
  match goal with IH : _ = _ -> _ |- _ =>
    destruct (IH eq_refl) as [g1 [g2 [? [? ?]]]] end.
  eauto 7 using Grades.vle_trans.
Qed.

(** * Examples *)

(** [x + x] is 2-sensitive in [x], and not 1-sensitive. *)

Example add_self_two : sens (vcons two vzero) (add (var 0) (var 0)).
Proof.
  eapply Sn_sub; [apply Sn_add; apply Sn_var |].
  apply Grades.vle_eq. intros [|y]; [reflexivity |].
  unfold vadd, vunit, vcons, vzero. simpl Nat.eqb. apply add_zero_l.
Qed.

Lemma two_not_le_one : ~ gle two gone.
Proof. cbv. intros H. apply H. reflexivity. Qed.

Example add_self_not_one : ~ sens (vcons gone vzero) (add (var 0) (var 0)).
Proof.
  intros H. apply sens_add_inv in H as [g1 [g2 [Hle [H1 H2]]]].
  apply sens_var_inv in H1, H2. apply two_not_le_one.
  change two with (gadd (vunit 0 0) (vunit 0 0)).
  eapply le_trans; [apply add_mono; [apply (H1 0) | apply (H2 0)] |].
  apply (Hle 0).
Qed.
