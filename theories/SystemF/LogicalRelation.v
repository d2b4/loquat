(** The interpretation of System F types over reducibility candidates,
    for call-by-value: each type denotes a set of closed values, given
    a candidate for each free type variable, and the interpretation
    commutes with renaming and substitution of types.

    Source: Written here, following Girard's reducibility candidates
    (thèse d'État, 1972; Girard, Lafont and Taylor, Proofs and Types,
    1989, reprinted for the Web 2003, chapter 14, §14.1.3, p. 115).
    There a candidate is a set of terms of one type closed under (CR
    1–3), and so never empty; in this call-by-value form a candidate is
    any set of terms, a type denotes a set of closed values, and an
    expression is related when it evaluates to a related value; the
    candidates then need no closure conditions.

    System: SystemF. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Relations Setoid Morphisms.
From Loquat.SystemF Require Import Syntax TypeSigma Typing.
Import ListNotations.

(** * Candidates and the interpretation *)

(** A candidate is any set of terms. *)
Definition cand : Type := tm -> Prop.

(** A closed term is unchanged by every term substitution. *)
Definition closed (t : tm) : Prop := forall tau, subst tau t = t.

(** [V A rho v]: [v] is a closed value in the interpretation of [A],
    where [rho n] interprets type variable [n]. A type abstraction is
    related when every instantiation, at every type [B] and every
    candidate [R] for its bound variable, evaluates to a related value;
    this quantification over all candidates is Girard's step. *)
Fixpoint V (A : ty) (rho : nat -> cand) (v : tm) : Prop :=
  value v /\ closed v /\
  match A with
  | TVar n => rho n v
  | TArr A B => exists C t, v = lam C t /\
      forall u, V A rho u -> exists w, steps (subst1 u t) w /\ V B rho w
  | TAll A => exists t, v = tlam t /\
      forall B (R : cand),
        exists w, steps (subst1_tm_ty B t) w /\ V A (scons R rho) w
  end.

(** [E A rho t]: [t] evaluates to a value in [V A rho]. *)
Definition E (A : ty) (rho : nat -> cand) (t : tm) : Prop :=
  exists w, steps t w /\ V A rho w.

Lemma V_value A rho v : V A rho v -> value v.
Proof. destruct A; simpl; tauto. Qed.

Lemma V_closed A rho v : V A rho v -> closed v.
Proof. destruct A; simpl; tauto. Qed.

(** * The interpretation depends only on the candidates' closed values *)

Lemma V_ext A : forall rho rho',
  (forall n v, value v -> closed v -> (rho n v <-> rho' n v)) ->
  forall v, V A rho v <-> V A rho' v.
Proof.
  induction A as [n | A IHA B IHB | A IHA]; intros rho rho' H v; simpl.
  - split; intros [Hv [Hc Hr]]; repeat split; auto; apply (H n v); auto.
  - setoid_rewrite (IHA rho rho' H). setoid_rewrite (IHB rho rho' H).
    reflexivity.
  - assert (HR : forall R w, V A (scons R rho) w <-> V A (scons R rho') w).
    { intros R. apply IHA. intros [|n] w Hv Hc; simpl; [reflexivity | auto]. }
    setoid_rewrite HR. reflexivity.
Qed.

(** * Renaming and substitution *)

Lemma V_ren A : forall xi rho v,
  V (ren_ty xi A) rho v <-> V A (fun n => rho (xi n)) v.
Proof.
  induction A as [n | A IHA B IHB | A IHA]; intros xi rho v; simpl.
  - reflexivity.
  - setoid_rewrite IHA. setoid_rewrite IHB. reflexivity.
  - assert (HR : forall R w, V (ren_ty (up_ren xi) A) (scons R rho) w <->
                             V A (scons R (fun n => rho (xi n))) w).
    { intros R w. rewrite IHA. apply V_ext.
      intros [|n] u _ _; reflexivity. }
    setoid_rewrite HR. reflexivity.
Qed.

(** A shifted type means under an extended environment what the type
    meant before. *)
Corollary V_shift A R rho v : V (ren_ty S A) (scons R rho) v <-> V A rho v.
Proof. rewrite V_ren. reflexivity. Qed.

Lemma V_subst A : forall s rho v,
  V (subst_ty s A) rho v <-> V A (fun n => V (s n) rho) v.
Proof.
  induction A as [n | A IHA B IHB | A IHA]; intros s rho v; simpl.
  - split; [intros H; eauto using V_value, V_closed | tauto].
  - setoid_rewrite IHA. setoid_rewrite IHB. reflexivity.
  - assert (HR : forall R w, V (subst_ty (up_ty s) A) (scons R rho) w <->
                             V A (scons R (fun n => V (s n) rho)) w).
    { intros R w. rewrite IHA. apply V_ext.
      intros [|n] u Hv Hc; simpl; [tauto | apply V_shift]. }
    setoid_rewrite HR. reflexivity.
Qed.

(** Instantiation is interpreted by the interpretation of the
    instance. *)
Corollary V_subst1 A B rho v :
  V (subst1_ty B A) rho v <-> V A (scons (V B rho) rho) v.
Proof.
  unfold subst1_ty. rewrite V_subst. apply V_ext.
  intros [|n] u Hv Hc; simpl; tauto.
Qed.
