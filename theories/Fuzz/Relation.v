(** The binary logical relation of Fuzz's metric preservation: closed
    values of a type at most a given distance apart, terms that
    evaluate to such values, and substitutions related pointwise.

    Source: Written here, following the step-indexed metric logical
    relation of Reed and Pierce (Distance Makes the Types Grow
    Stronger, ICFP 2010, author's copy), Appendix A.2, Fig. 7 (p. 14),
    whose functions send arguments [s] apart to results [r + s] apart;
    not their metric of Fig. 5 (p. 11), which relates functions at one
    argument and which Lemmas A.5 and A.6 (p. 14) show it agrees with.
    Their relation is step-indexed for the nontermination that recursive
    types bring (Appendix A.1, p. 13); this core has none, so the
    relation is defined by recursion on types, with no index.

    System: Fuzz. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import QArith List Relations.
From Loquat.Fuzz Require Import
  Grade Syntax Typing Sensitivity Substitution Metric.
Import ListNotations.

Implicit Types (t u v w : tm) (sigma : nat -> tm) (d : vec).

(** * The relation *)

(** [V A r v1 v2]: [v1] and [v2] are closed values of type [A] at most
    [r] apart. Numbers are as far apart as their difference; functions
    send arguments [r'] apart to results [r + r'] apart; the distances
    of the components of a pair add up; and a box [!s] scales the
    distance of its contents by [s]. *)
Fixpoint V (A : ty) (r : grade) (v1 v2 : tm) : Prop :=
  has_type [] v1 A /\ has_type [] v2 A /\
  match A with
  | TNum => exists a b, v1 = const a /\ v2 = const b /\ qdist_le (a - b) r
  | TArr A1 A2 => exists t1 t2, v1 = lam A1 t1 /\ v2 = lam A1 t2 /\
      forall r' w1 w2, V A1 r' w1 w2 -> exists u1 u2,
        steps (subst1 w1 t1) u1 /\ steps (subst1 w2 t2) u2 /\
        V A2 (gadd r r') u1 u2
  | TTensor A1 A2 => exists p1 q1 p2 q2 r1 r2,
      v1 = pair p1 q1 /\ v2 = pair p2 q2 /\ gle (gadd r1 r2) r /\
      V A1 r1 p1 p2 /\ V A2 r2 q1 q2
  | TBang s A1 => exists w1 w2 r', v1 = box s w1 /\ v2 = box s w2 /\
      gle (gmul s r') r /\ V A1 r' w1 w2
  end.

(** [E A r t1 t2]: [t1] and [t2] evaluate to values related at [r]. *)
Definition E (A : ty) (r : grade) (t1 t2 : tm) : Prop :=
  exists v1 v2, steps t1 v1 /\ steps t2 v2 /\ V A r v1 v2.

Lemma V_typed A r v1 v2 :
  V A r v1 v2 -> has_type [] v1 A /\ has_type [] v2 A.
Proof. destruct A; simpl; tauto. Qed.

Lemma V_value A : forall r v1 v2, V A r v1 v2 -> value v1 /\ value v2.
Proof.
  induction A as [| A1 _ A2 _ | A1 IH1 A2 IH2 | s A1 IH];
    intros r v1 v2 (_ & _ & H).
  - destruct H as (a & b & -> & -> & _). split; constructor.
  - destruct H as (t1 & t2 & -> & -> & _). split; constructor.
  - destruct H as (p1 & q1 & p2 & q2 & r1 & r2 & -> & -> & _ & H1 & H2).
    destruct (IH1 _ _ _ H1), (IH2 _ _ _ H2). split; constructor; assumption.
  - destruct H as (w1 & w2 & r' & -> & -> & _ & H1).
    destruct (IH _ _ _ H1). split; constructor; assumption.
Qed.

(** Values related at a distance are related at any larger one. *)
Lemma V_mono A : forall r r' v1 v2, V A r v1 v2 -> gle r r' -> V A r' v1 v2.
Proof.
  induction A as [| A1 _ A2 IH2 | A1 _ A2 _ | s A1 _];
    intros r r' v1 v2 (H1 & H2 & H) Hle; cbn [V];
    (split; [exact H1 | split; [exact H2 |]]).
  - destruct H as (a & b & E1 & E2 & Hd). exists a, b.
    split; [exact E1 | split; [exact E2 | eapply qdist_le_mono; eauto]].
  - destruct H as (t1 & t2 & E1 & E2 & Hf). exists t1, t2.
    split; [exact E1 | split; [exact E2 |]]. intros r'' w1 w2 Hw.
    destruct (Hf r'' w1 w2 Hw) as (u1 & u2 & Hu1 & Hu2 & HV).
    exists u1, u2. split; [exact Hu1 | split; [exact Hu2 |]].
    eapply IH2; [exact HV | apply add_mono; [exact Hle | apply le_refl]].
  - destruct H as (p1 & q1 & p2 & q2 & r1 & r2 & E1 & E2 & Hr & HV1 & HV2).
    exists p1, q1, p2, q2, r1, r2. split; [exact E1 | split; [exact E2 |]].
    split; [eapply le_trans; eassumption | split; assumption].
  - destruct H as (w1 & w2 & r'' & E1 & E2 & Hr & HV).
    exists w1, w2, r''. split; [exact E1 | split; [exact E2 |]].
    split; [eapply le_trans; eassumption | exact HV].
Qed.

(** * Related substitutions *)

Definition Vsubst (G : ctx) d sigma1 sigma2 : Prop :=
  (forall x A, nth_error G x = Some A -> V A (d x) (sigma1 x) (sigma2 x)) /\
  (forall x tau, subst tau (sigma1 x) = sigma1 x) /\
  (forall x tau, subst tau (sigma2 x) = sigma2 x).

Lemma Vsubst_cons G d sigma1 sigma2 A r w1 w2 :
  Vsubst G d sigma1 sigma2 -> V A r w1 w2 ->
  Vsubst (A :: G) (vcons r d) (scons w1 sigma1) (scons w2 sigma2).
Proof.
  intros (HV & H1 & H2) Hw. destruct (V_typed _ _ _ _ Hw) as [Hw1 Hw2].
  split; [| split].
  - intros [|x] B Hx; simpl in Hx |- *; [injection Hx as <-; exact Hw | auto].
  - intros [|x] tau; simpl; [eapply closed_subst, Hw1 | apply H1].
  - intros [|x] tau; simpl; [eapply closed_subst, Hw2 | apply H2].
Qed.

Lemma Vsubst_typed G t A d sigma1 sigma2 :
  has_type G t A -> Vsubst G d sigma1 sigma2 ->
  has_type [] (subst sigma1 t) A /\ has_type [] (subst sigma2 t) A.
Proof.
  intros Ht (HV & _ & _). split; eapply typing_subst; try exact Ht;
    intros x B Hx; apply (V_typed _ _ _ _ (HV x B Hx)).
Qed.
