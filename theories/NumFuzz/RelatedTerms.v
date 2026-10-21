(** Terms and substitutions in the binary relation of NumFuzz's error
    soundness: terms that reduce, ideally and with rounding, to related
    results, computations that return related values, and
    substitutions related pointwise, each side of which closes a
    well-typed term in the unary relation of normalization.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2, §4.4,
    Definition 4.16, p. 21, and the proof of Corollary 4.20, p. 22),
    with the relation of `NumFuzz/Relation.v`, as the related terms and
    substitutions of `Fuzz/Relation.v` (Reed and Pierce, ICFP 2010).

    System: NumFuzz. Layer: semantic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, NumFuzz.Reducibility,
    NumFuzz.Normalization, NumFuzz.Relation, Fuzz.Grade, LibSteps.Steps,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import
  Syntax Typing Reducibility Normalization Relation.
From Loquat.LibSteps Require Import Steps.

Section RelatedTerms.

Context {R Ops : Type}.
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R) (M : metric R).
Local Notation tm := (tm R Ops).
Local Notation stepsI := (@steps R Ops op_fun (fun k => k)).
Local Notation stepsF := (@steps R Ops op_fun rho).
Local Notation VI := (V op_fun (fun k => k)).
Local Notation VF := (V op_fun rho).
Local Notation Vd := (Vd op_fun rho M).

(** * Terms related at a distance *)

(** [Ed A r t1 t2]: [t1] and [t2] reduce to results related at [r]. *)
Definition Ed (A : ty) (r : grade) (t1 t2 : tm) : Prop :=
  exists u1 u2, stepsI t1 u1 /\ result u1 /\ stepsF t2 u2 /\ result u2 /\
    Vd A r u1 u2.

Lemma Ed_mono A r r' (t1 t2 : tm) : Ed A r t1 t2 -> gle r r' -> Ed A r' t1 t2.
Proof.
  intros (u1 & u2 & Hu1 & Hr1 & Hu2 & Hr2 & HV) Hle.
  exists u1, u2. do 4 (split; [assumption |]). eapply Vd_mono; eassumption.
Qed.

Lemma Ed_inf A (t1 t2 : tm) :
  E op_fun (fun k => k) A t1 -> E op_fun rho A t2 -> Ed A inf t1 t2.
Proof.
  intros (u1 & Hu1 & Hr1 & H1) (u2 & Hu2 & Hr2 & H2).
  exists u1, u2. do 4 (split; [assumption |]). apply Vd_inf; assumption.
Qed.

Lemma Ed_back A r (t1 t1' t2 t2' : tm) :
  stepsI t1 t1' -> stepsF t2 t2' -> Ed A r t1' t2' -> Ed A r t1 t2.
Proof.
  intros H1 H2 (u1 & u2 & Hu1 & Hr1 & Hu2 & Hr2 & HV). exists u1, u2.
  split; [eapply steps_trans; eassumption | split; [exact Hr1 |]].
  split; [eapply steps_trans; eassumption | split; assumption].
Qed.

Lemma Ed_step A r (t1 t1' t2 t2' : tm) :
  step op_fun (fun k => k) t1 t1' -> step op_fun rho t2 t2' ->
  Ed A r t1' t2' -> Ed A r t1 t2.
Proof.
  intros H1 H2. apply Ed_back; (econstructor; [eassumption | constructor]).
Qed.

(** A value of a type other than a monad's is a result. *)
Lemma V_result rh A (v : tm) : V op_fun rh A v ->
  result v \/ exists q B, A = TMon q B.
Proof.
  intros H. pose proof (V_value _ _ _ _ H) as Hv.
  destruct A; cbn in H; [left .. | right; eauto].
  - subst. constructor.
  - destruct H as [k ->]. constructor.
  - destruct H as (a & b & -> & _). inversion Hv. constructor; assumption.
  - destruct H as (a & b & -> & _). inversion Hv. constructor; assumption.
  - destruct H as [(a & -> & _) | (b & -> & _)];
      inversion Hv; constructor; assumption.
  - destruct H as (e & -> & _). constructor.
  - destruct H as (a & -> & _). inversion Hv. constructor; assumption.
Qed.

(** Computations related at [r] return values related at [r] plus
    their bound, and conversely. *)
Lemma Vd_mon q A r (v1 v2 w1 w2 : tm) : value v1 -> value v2 ->
  stepsI v1 (ret w1) -> stepsF v2 (ret w2) -> Vd A (gadd r q) w1 w2 ->
  Vd (TMon q A) r v1 v2.
Proof.
  intros Hv1 Hv2 Hs1 Hs2 HA. destruct (Vd_V _ _ _ _ _ _ _ HA) as [H1 H2].
  split; [split; [exact Hv1 | eauto] |].
  split; [split; [exact Hv2 | eauto] | eauto].
Qed.

Lemma Ed_mon q A r (t1 t2 : tm) : Ed (TMon q A) r t1 t2 <->
  exists w1 w2, stepsI t1 (ret w1) /\ stepsF t2 (ret w2) /\
    Vd A (gadd r q) w1 w2.
Proof.
  split.
  - intros (u1 & u2 & Hu1 & Hr1 & Hu2 & Hr2 & _ & _ & w1 & w2 & Hw1 & Hw2 & HA).
    pose proof (steps_result _ _ _ _ Hr1 Hw1) as E1.
    pose proof (steps_result _ _ _ _ Hr2 Hw2) as E2.
    rewrite <- E1 in Hu1. rewrite <- E2 in Hu2. eauto.
  - intros (w1 & w2 & Hw1 & Hw2 & HA).
    destruct (Vd_value _ _ _ _ _ _ _ HA) as [Hv1 Hv2].
    exists (ret w1), (ret w2).
    split; [exact Hw1 | split; [constructor; exact Hv1 |]].
    split; [exact Hw2 | split; [constructor; exact Hv2 |]].
    apply (Vd_mon q A r _ _ w1 w2); try constructor; assumption.
Qed.

(** Related values reduce to related results. *)
Lemma Vd_Ed A r (v1 v2 : tm) : Vd A r v1 v2 -> Ed A r v1 v2.
Proof.
  intros H. destruct (Vd_V _ _ _ _ _ _ _ H) as [H1 H2].
  assert (Hmon : forall q B, A = TMon q B -> Ed A r v1 v2).
  { intros q B ->. apply Ed_mon.
    destruct H as (_ & _ & w1 & w2 & Hw1 & Hw2 & HA). eauto. }
  destruct (V_result _ _ _ H1) as [R1 | (q & B & E)]; [| exact (Hmon q B E)].
  destruct (V_result _ _ _ H2) as [R2 | (q & B & E)]; [| exact (Hmon q B E)].
  exists v1, v2. split; [constructor | split; [exact R1 |]].
  split; [constructor | split; [exact R2 | exact H]].
Qed.

(** A related computation is related at a larger bound, when the sum
    of distance and bound grows. *)
Lemma Vd_mon_le q q' A r r' (v1 v2 : tm) : Vd (TMon q A) r v1 v2 ->
  gle (gadd r q) (gadd r' q') -> Vd (TMon q' A) r' v1 v2.
Proof.
  intros (H1 & H2 & w1 & w2 & Hw1 & Hw2 & HA) Hle.
  destruct H1 as [Hv1 _], H2 as [Hv2 _].
  eapply Vd_mon; try eassumption. eapply Vd_mono; eassumption.
Qed.

Lemma Ed_mon_le q q' A r r' (t1 t2 : tm) : Ed (TMon q A) r t1 t2 ->
  gle (gadd r q) (gadd r' q') -> Ed (TMon q' A) r' t1 t2.
Proof.
  intros H Hle. apply Ed_mon in H as (w1 & w2 & Hw1 & Hw2 & HA).
  apply Ed_mon. exists w1, w2. split; [exact Hw1 | split; [exact Hw2 |]].
  eapply Vd_mono; eassumption.
Qed.

(** * Related substitutions *)

(** Two substitutions of values, each pair related at its variable's
    type and the distance [d x]. *)
Definition GVd (G : ctx) (d : vec) (sigma1 sigma2 : nat -> tm) : Prop :=
  (forall x, value (sigma1 x)) /\ (forall x, value (sigma2 x)) /\
  forall x A, nth_error G x = Some A -> Vd A (d x) (sigma1 x) (sigma2 x).

Lemma GVd_cons G d sigma1 sigma2 A r (w1 w2 : tm) :
  GVd G d sigma1 sigma2 -> Vd A r w1 w2 ->
  GVd (A :: G) (vcons r d) (scons w1 sigma1) (scons w2 sigma2).
Proof.
  intros (Hv1 & Hv2 & H) Hw. destruct (Vd_value _ _ _ _ _ _ _ Hw) as [Hw1 Hw2].
  split; [| split].
  - intros [|x]; [exact Hw1 | apply Hv1].
  - intros [|x]; [exact Hw2 | apply Hv2].
  - intros [|x] B Hx; cbn in Hx.
    + injection Hx as <-. exact Hw.
    + exact (H x B Hx).
Qed.

(** Each side of related substitutions is in the unary relation. *)
Lemma GVd_GV G d sigma1 sigma2 : GVd G d sigma1 sigma2 ->
  GV op_fun (fun k => k) G sigma1 /\ GV op_fun rho G sigma2.
Proof.
  intros (Hv1 & Hv2 & H). split; split; try assumption;
    intros x A Hx; apply (Vd_V _ _ _ _ _ _ _ (H x A Hx)).
Qed.

End RelatedTerms.

Arguments GVd_cons {R Ops op_fun rho M G d sigma1 sigma2 A r w1 w2}.

Section Unary.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R) (M : metric R).
Local Notation tm := (tm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).
Local Notation VI := (V op_fun (fun k => k)).
Local Notation VF := (V op_fun rho).
Local Notation GVd := (GVd op_fun rho M).

(** Each side of related substitutions closes a term in the unary
    relation. *)
Lemma unary G g (e : tm) A d sigma1 sigma2 :
  has_type G g e A -> GVd G d sigma1 sigma2 ->
  (E op_fun (fun k => k) A (subst sigma1 e) /\
   E op_fun rho A (subst sigma2 e)) /\
  (value e -> VI A (subst sigma1 e) /\ VF A (subst sigma2 e)).
Proof.
  intros H Hs. destruct (GVd_GV op_fun rho M _ _ _ _ Hs) as [H1 H2].
  pose proof (fundamental op_ty eps op_fun (fun k => k) _ _ _ _ H _ H1) as F1.
  pose proof (fundamental op_ty eps op_fun rho _ _ _ _ H _ H2) as F2.
  split; [split; [apply F1 | apply F2] |].
  intros Hv. split; [apply F1 | apply F2]; exact Hv.
Qed.

End Unary.

Arguments unary {R Ops} op_ty eps op_fun rho M {G g e A d sigma1 sigma2}.
