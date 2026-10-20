(** Error soundness for NumFuzz: a closed computation of type
    [M r num] returns, run ideally and run with rounding, two numbers
    at most [r] apart; and with one numeric input, inputs apart give
    results apart by the input's sensitivity times their distance plus
    [r].

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2): the
    error soundness of Corollary 4.20, p. 22, which the paper derives
    from its metric semantics by pairing it with the ideal and
    floating-point semantics (Lemmas 4.18 and 4.19, pp. 21-22); here
    it is the fundamental lemma of `NumFuzz/Fundamental.v` at the
    identity substitution, as Fuzz's metric preservation in
    `Fuzz/Bound.v` gives its sensitivity corollary.

    System: NumFuzz. Layer: semantic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Sigma, NumFuzz.Typing,
    NumFuzz.Reducibility, NumFuzz.Relation, NumFuzz.RelatedTerms,
    NumFuzz.Fundamental, Fuzz.Grade, Fuzz.Metric, LibGrades.Grades,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade Metric.
From Loquat.NumFuzz Require Import
  Syntax Sigma Typing Reducibility Relation RelatedTerms Fundamental.
Import ListNotations.

Section Bound.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R) (M : metric R).
Local Notation tm := (tm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).
Local Notation stepsI := (@steps R Ops op_fun (fun k => k)).
Local Notation stepsF := (@steps R Ops op_fun rho).
Local Notation VI := (V op_fun (fun k => k)).
Local Notation VF := (V op_fun rho).
Local Notation Vd := (Vd op_fun rho M).
Local Notation Ed := (Ed op_fun rho M).
Local Notation GVd := (GVd op_fun rho M).

(** Rounding moves a number at most [eps], and each operation is
    non-expansive from its argument type to numbers. *)
Hypothesis rho_near : forall k, near M k (rho k) eps.
Hypothesis op_near : forall o r (v1 v2 : tm),
  Vd (op_ty o) r v1 v2 -> near M (op_fun o v1) (op_fun o v2) r.

(** * Error soundness *)

Lemma GVd_id ds : GVd [] ds var var.
Proof.
  split; [| split]; [constructor | constructor |].
  intros [|x] A Hx; discriminate.
Qed.

(** A closed computation of type [M r num] returns, run ideally and
    run with rounding, two numbers at most [r] apart. *)
Theorem error_soundness g (e : tm) r : has_type [] g e (TMon r TNum) ->
  exists a b, stepsI e (ret (const a)) /\ stepsF e (ret (const b)) /\
    near M a b r.
Proof.
  intros H.
  pose proof (proj1 (metric_preservation op_ty eps op_fun rho M
    rho_near op_near _ _ _ _ H vzero var var (GVd_id _))) as HE.
  rewrite !subst_id_ext in HE by reflexivity.
  apply Ed_mon in HE as (w1 & w2 & Hw1 & Hw2 & _ & _ & a & b & -> & -> & Hn).
  cbn [length dot] in Hn. rewrite add_zero_l in Hn. eauto.
Qed.

(** With one numeric input [s]-sensitively used, inputs [c] apart give
    an ideal and a rounded result at most [s] times [c] plus [r]
    apart. *)
Corollary error_sensitivity s (e : tm) r a b c :
  has_type [TNum] (vcons s vzero) e (TMon r TNum) -> near M a b c ->
  exists a' b', stepsI (subst1 (const a) e) (ret (const a')) /\
    stepsF (subst1 (const b) e) (ret (const b')) /\
    near M a' b' (gadd (gmul s c) r).
Proof.
  intros H Hab.
  assert (Hc : Vd TNum c (const a) (const b)) by (apply Vd_const, Hab).
  pose proof (proj1 (metric_preservation op_ty eps op_fun rho M
    rho_near op_near _ _ _ _ H _ _ _
    (GVd_cons (GVd_id vzero) Hc))) as HE.
  apply Ed_mon in HE as (w1 & w2 & Hw1 & Hw2 & _ & _ & a' & b' & -> & -> & Hn).
  exists a', b'. split; [exact Hw1 | split; [exact Hw2 |]].
  cbn [length] in Hn. rewrite dot_cons, dot_zero in Hn.
  rewrite (add_comm _ gzero), add_zero_l in Hn. exact Hn.
Qed.

End Bound.

