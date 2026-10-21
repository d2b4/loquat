(** The binary logical relation of NumFuzz's error soundness: a value
    run with exact numbers beside a value run with rounding, at most a
    given distance apart, and the introductions that relate values.
    Numbers are compared by a metric given as a parameter; terms and
    substitutions are related in `NumFuzz/RelatedTerms.v`.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2, §4),
    whose proof interprets types as metric spaces (Definition 4.8,
    p. 16) and the monad [M u] as the neighborhood monad (Definition
    4.3, p. 14): pairs of an ideal and a floating-point value at most
    [u] apart, as far from another pair as their ideal values are. The
    relation here holds of two runs, the left one ideal (rounding is
    the identity) and the right one floating-point, as in Definition
    4.16, p. 21; at [M u A] the ideal result of one lies within the
    distance plus [u] of the floating-point result of the other, which
    is how the paper's two bounds combine by the triangle inequality in
    its proof of Corollary 4.20, p. 22. The metric on numbers is a
    relation [near a b r], read [d(a, b) <= r], with the laws of an
    extended pseudo-metric (Definition 4.1, p. 12) but symmetry, which
    no proof here uses. The relation by recursion on types follows the
    metric relation of `Fuzz/Relation.v` (Reed and Pierce, ICFP 2010),
    and each side keeps the unary relation of `NumFuzz/Reducibility.v`,
    so that any two values of a type are related at infinity.

    System: NumFuzz. Layer: semantic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, NumFuzz.Reducibility,
    Fuzz.Grade, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Syntax Typing Reducibility.

(** * Metrics on numbers *)

(** [near a b r]: [a] and [b] are at most [r] apart. *)
Record metric (R : Type) : Type := {
  near : R -> R -> grade -> Prop;
  near_mono : forall a b r s, near a b r -> gle r s -> near a b s;
  near_inf : forall a b, near a b inf;
  near_refl : forall a, near a a gzero;
  near_trans : forall a b c r s,
    near a b r -> near b c s -> near a c (gadd r s)
}.

Arguments near {R} _ _ _ _.

(** The discrete metric, in which distinct numbers are infinitely far
    apart, is one. *)
Example discrete_metric (R : Type) : metric R.
Proof.
  refine {| near a b r := a = b \/ r = inf |}.
  - intros a b r s [-> | ->] Hle; [now left | right].
    destruct s; [contradiction | reflexivity].
  - right. reflexivity.
  - left. reflexivity.
  - intros a b c r s [-> | ->] [-> | ->]; auto.
    destruct r; right; reflexivity.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Section Relation.

Context {R Ops : Type}.
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R) (M : metric R).
Local Notation tm := (tm R Ops).
Local Notation stepsI := (@steps R Ops op_fun (fun k => k)).
Local Notation stepsF := (@steps R Ops op_fun rho).
Local Notation VI := (V op_fun (fun k => k)).
Local Notation VF := (V op_fun rho).

(** * The relation *)

(** [Vd A r v1 v2]: [v1], run ideally, and [v2], run with rounding, are
    values of type [A] at most [r] apart. A cartesian pair is as far
    apart as its farther component, the components of a tensor add
    their distances, values of a sum are infinitely far apart when they
    take different sides, a box [!s] scales the distance of its
    contents, and a computation of [M u A] returns values at most [r]
    plus [u] apart. *)
Fixpoint Vd (A : ty) (r : grade) (v1 v2 : tm) : Prop :=
  VI A v1 /\ VF A v2 /\
  match A with
  | TUnit => True
  | TNum => exists a b, v1 = const a /\ v2 = const b /\ near M a b r
  | TWith A B => exists a1 b1 a2 b2, v1 = wpair a1 b1 /\ v2 = wpair a2 b2 /\
      Vd A r a1 a2 /\ Vd B r b1 b2
  | TTensor A B => exists a1 b1 a2 b2 r1 r2,
      v1 = tpair a1 b1 /\ v2 = tpair a2 b2 /\ gle (gadd r1 r2) r /\
      Vd A r1 a1 a2 /\ Vd B r2 b1 b2
  | TSum A B =>
      (exists a1 a2, v1 = inl a1 /\ v2 = inl a2 /\ Vd A r a1 a2) \/
      (exists b1 b2, v1 = inr b1 /\ v2 = inr b2 /\ Vd B r b1 b2) \/
      r = inf
  | TArr A B => exists e1 e2, v1 = lam A e1 /\ v2 = lam A e2 /\
      forall r' w1 w2, Vd A r' w1 w2 -> exists u1 u2,
        stepsI (subst1 w1 e1) u1 /\ result u1 /\
        stepsF (subst1 w2 e2) u2 /\ result u2 /\ Vd B (gadd r r') u1 u2
  | TBang s A => exists a1 a2 r', v1 = box s a1 /\ v2 = box s a2 /\
      gle (gmul s r') r /\ Vd A r' a1 a2
  | TMon u A => exists w1 w2, stepsI v1 (ret w1) /\ stepsF v2 (ret w2) /\
      Vd A (gadd r u) w1 w2
  end.


Lemma Vd_V A r (v1 v2 : tm) : Vd A r v1 v2 -> VI A v1 /\ VF A v2.
Proof. destruct A; cbn [Vd]; tauto. Qed.

Lemma Vd_value A r (v1 v2 : tm) : Vd A r v1 v2 -> value v1 /\ value v2.
Proof.
  intros H. destruct (Vd_V _ _ _ _ H) as [H1 H2].
  split; eapply V_value; eassumption.
Qed.

(** Values related at a distance are related at any larger one. *)
Lemma Vd_mono A : forall r r' (v1 v2 : tm),
  Vd A r v1 v2 -> gle r r' -> Vd A r' v1 v2.
Proof.
  induction A as [| | A IHA B IHB | A IHA B IHB | A IHA B IHB
                 | A IHA B IHB | s A IHA | u A IHA];
    intros r r' v1 v2 (H1 & H2 & H) Hle; cbn [Vd];
    (split; [exact H1 | split; [exact H2 |]]).
  - exact I.
  - destruct H as (a & b & E1 & E2 & Hn). exists a, b.
    split; [exact E1 | split; [exact E2 | eapply near_mono; eassumption]].
  - destruct H as (a1 & b1 & a2 & b2 & E1 & E2 & Ha & Hb).
    exists a1, b1, a2, b2. split; [exact E1 | split; [exact E2 |]].
    split; [eapply IHA | eapply IHB]; eassumption.
  - destruct H as (a1 & b1 & a2 & b2 & r1 & r2 & E1 & E2 & Hr & Ha & Hb).
    exists a1, b1, a2, b2, r1, r2. split; [exact E1 | split; [exact E2 |]].
    split; [eapply le_trans; eassumption | split; assumption].
  - destruct H as [(a1 & a2 & E1 & E2 & Ha) | [(b1 & b2 & E1 & E2 & Hb) | ->]].
    + left. exists a1, a2. split; [exact E1 | split; [exact E2 |]].
      eapply IHA; eassumption.
    + right; left. exists b1, b2. split; [exact E1 | split; [exact E2 |]].
      eapply IHB; eassumption.
    + right; right. destruct r'; [contradiction | reflexivity].
  - destruct H as (e1 & e2 & E1 & E2 & Hf). exists e1, e2.
    split; [exact E1 | split; [exact E2 |]]. intros r'' w1 w2 Hw.
    destruct (Hf r'' w1 w2 Hw) as (u1 & u2 & Hu1 & Hr1 & Hu2 & Hr2 & HB).
    exists u1, u2. do 4 (split; [assumption |]).
    eapply IHB; [exact HB | apply add_mono; [exact Hle | apply le_refl]].
  - destruct H as (a1 & a2 & r'' & E1 & E2 & Hr & Ha).
    exists a1, a2, r''. split; [exact E1 | split; [exact E2 |]].
    split; [eapply le_trans; eassumption | exact Ha].
  - destruct H as (w1 & w2 & Hw1 & Hw2 & HA). exists w1, w2.
    split; [exact Hw1 | split; [exact Hw2 |]].
    eapply IHA; [exact HA | apply add_mono; [exact Hle | apply le_refl]].
Qed.

(** Any value run ideally and any run with rounding, of one type, are
    related at infinity. *)
Lemma Vd_inf A : forall (v1 v2 : tm), VI A v1 -> VF A v2 -> Vd A inf v1 v2.
Proof.
  induction A as [| | A IHA B IHB | A IHA B IHB | A IHA B IHB
                 | A IHA B IHB | s A IHA | u A IHA];
    intros v1 v2 H1 H2; cbn [Vd];
    (split; [exact H1 | split; [exact H2 |]]).
  - exact I.
  - destruct H1 as [a ->], H2 as [b ->]. exists a, b.
    split; [reflexivity | split; [reflexivity | apply near_inf]].
  - destruct H1 as (a1 & b1 & -> & Ha1 & Hb1),
      H2 as (a2 & b2 & -> & Ha2 & Hb2).
    exists a1, b1, a2, b2. split; [reflexivity | split; [reflexivity |]].
    split; [apply IHA | apply IHB]; assumption.
  - destruct H1 as (a1 & b1 & -> & Ha1 & Hb1),
      H2 as (a2 & b2 & -> & Ha2 & Hb2).
    exists a1, b1, a2, b2, inf, inf.
    split; [reflexivity | split; [reflexivity | split; [exact I |]]].
    split; [apply IHA | apply IHB]; assumption.
  - right; right. reflexivity.
  - destruct H1 as (e1 & -> & He1), H2 as (e2 & -> & He2). exists e1, e2.
    split; [reflexivity | split; [reflexivity |]]. intros r' w1 w2 Hw.
    destruct (Vd_V _ _ _ _ Hw) as [Hw1 Hw2].
    destruct (He1 w1 Hw1) as (u1 & Hu1 & Hr1 & HB1).
    destruct (He2 w2 Hw2) as (u2 & Hu2 & Hr2 & HB2).
    exists u1, u2. do 4 (split; [assumption |]). exact (IHB _ _ HB1 HB2).
  - destruct H1 as (a1 & -> & Ha1), H2 as (a2 & -> & Ha2).
    exists a1, a2, inf. split; [reflexivity | split; [reflexivity |]].
    split; [destruct (gmul s inf); exact I | apply IHA; assumption].
  - destruct H1 as (_ & w1 & Hw1 & HA1), H2 as (_ & w2 & Hw2 & HA2).
    exists w1, w2. split; [exact Hw1 | split; [exact Hw2 |]].
    exact (IHA _ _ HA1 HA2).
Qed.


(** * Related introductions *)

Lemma Vd_const r a b : near M a b r -> Vd TNum r (const a) (const b).
Proof. intros H. split; [cbn; eauto | split; [cbn; eauto | eauto]]. Qed.

Lemma Vd_wpair A B r (a1 b1 a2 b2 : tm) : Vd A r a1 a2 -> Vd B r b1 b2 ->
  Vd (TWith A B) r (wpair a1 b1) (wpair a2 b2).
Proof.
  intros Ha Hb. destruct (Vd_V _ _ _ _ Ha), (Vd_V _ _ _ _ Hb).
  split; [cbn; eauto | split; [cbn; eauto |]]. do 4 eexists. eauto.
Qed.

Lemma Vd_tpair A B r1 r2 r (a1 b1 a2 b2 : tm) :
  Vd A r1 a1 a2 -> Vd B r2 b1 b2 -> gle (gadd r1 r2) r ->
  Vd (TTensor A B) r (tpair a1 b1) (tpair a2 b2).
Proof.
  intros Ha Hb Hr. destruct (Vd_V _ _ _ _ Ha), (Vd_V _ _ _ _ Hb).
  split; [cbn; eauto | split; [cbn; eauto |]]. do 6 eexists. eauto 7.
Qed.

Lemma Vd_inl A B r (a1 a2 : tm) : Vd A r a1 a2 ->
  Vd (TSum A B) r (inl a1) (inl a2).
Proof.
  intros Ha. destruct (Vd_V _ _ _ _ Ha).
  split; [cbn; eauto | split; [cbn; eauto |]]. left. eauto.
Qed.

Lemma Vd_inr A B r (b1 b2 : tm) : Vd B r b1 b2 ->
  Vd (TSum A B) r (inr b1) (inr b2).
Proof.
  intros Hb. destruct (Vd_V _ _ _ _ Hb).
  split; [cbn; eauto | split; [cbn; eauto |]]. right; left. eauto.
Qed.

Lemma Vd_box s A r r' (a1 a2 : tm) : Vd A r' a1 a2 -> gle (gmul s r') r ->
  Vd (TBang s A) r (box s a1) (box s a2).
Proof.
  intros Ha Hr. destruct (Vd_V _ _ _ _ Ha).
  split; [cbn; eauto | split; [cbn; eauto |]]. do 3 eexists. eauto.
Qed.

End Relation.
