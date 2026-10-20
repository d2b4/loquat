(** The logical relation for NumFuzz's normalization: values that
    behave as values of a type, terms that reduce to one, and
    substitutions of such values. A value of monadic type is in the
    relation when it reduces to the return of a value in the relation
    at the type it returns. Grades play no part.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2): the
    reducibility predicate of Definition 3.6 and Fig. 4, p. 11. There a
    rounding is a value that does not step, so a computation is a tree
    of sequences and the predicate at a monadic type is indexed by the
    depth of the tree; here a rounding steps (`NumFuzz/Typing.v`), so a
    computation reduces to a return and no index is needed.

    System: NumFuzz. Layer: semantic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Sigma, NumFuzz.Typing,
    NumFuzz.Safety, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.NumFuzz Require Import Syntax Sigma Typing Safety.

Section Reducibility.

Context {R Ops : Type}.
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R).
Local Notation tm := (tm R Ops).
Local Notation step := (@step R Ops op_fun rho).
Local Notation steps := (@steps R Ops op_fun rho).

(** * Reduction sequences *)

Lemma steps_trans (a b c : tm) : steps a b -> steps b c -> steps a c.
Proof. unfold steps. induction 1; [auto | intros; econstructor; eauto]. Qed.

Lemma steps_let (e e' f : tm) : steps e e' -> steps (letin e f) (letin e' f).
Proof.
  unfold steps. induction 1; [constructor |].
  econstructor; [apply S_let; eassumption | assumption].
Qed.

Lemma steps_bind (e e' f : tm) :
  steps e e' -> steps (letbind e f) (letbind e' f).
Proof.
  unfold steps. induction 1; [constructor |].
  econstructor; [apply S_bind; eassumption | assumption].
Qed.

(** A result reduces only to itself. *)
Lemma steps_result (r t : tm) : result r -> steps r t -> t = r.
Proof.
  intros Hr Hs. unfold steps in Hs.
  destruct Hs as [| y z Hst Hrest]; [reflexivity |].
  exfalso. exact (result_no_step op_fun rho _ _ Hr Hst).
Qed.

(** * Substituting under a binder *)

Lemma subst1_scons (w : tm) sigma t :
  subst1 w (subst (up sigma) t) = subst (scons w sigma) t.
Proof.
  unfold subst1. apply subst_subst_ext.
  intros [|n]; cbn; [reflexivity |].
  rewrite subst_ren. now apply subst_id_ext.
Qed.

Lemma subst2_scons (v w : tm) sigma t :
  subst2 v w (subst (up (up sigma)) t) = subst (scons w (scons v sigma)) t.
Proof.
  unfold subst2. apply subst_subst_ext.
  intros [|[|n]]; cbn; [reflexivity | reflexivity |].
  rewrite !subst_ren. now apply subst_id_ext.
Qed.

(** * The logical relation *)

(** [V A v]: the value [v] behaves as a value of type [A]; terms in
    [E A] reduce to a result in [V A]. Grades play no part. *)
Fixpoint V (A : ty) (v : tm) : Prop :=
  match A with
  | TUnit => v = unit
  | TNum => exists k, v = const k
  | TWith A B => exists a b, v = wpair a b /\ V A a /\ V B b
  | TTensor A B => exists a b, v = tpair a b /\ V A a /\ V B b
  | TSum A B =>
      (exists a, v = inl a /\ V A a) \/ (exists b, v = inr b /\ V B b)
  | TArr A B => exists e, v = lam A e /\
      forall w, V A w -> exists r, steps (subst1 w e) r /\ result r /\ V B r
  | TBang s A => exists a, v = box s a /\ V A a
  | TMon _ A => value v /\ exists w, steps v (ret w) /\ V A w
  end.

Definition E (A : ty) (t : tm) : Prop :=
  exists r, steps t r /\ result r /\ V A r.

Lemma V_value A v : V A v -> value v.
Proof.
  revert v. induction A; cbn; intros v Hv.
  - subst. constructor.
  - destruct Hv as [k ->]. constructor.
  - destruct Hv as [a [b [-> [Ha Hb]]]]. constructor; auto.
  - destruct Hv as [a [b [-> [Ha Hb]]]]. constructor; auto.
  - destruct Hv as [[a [-> Ha]] | [b [-> Hb]]]; constructor; auto.
  - destruct Hv as [e [-> _]]. constructor.
  - destruct Hv as [a [-> Ha]]. constructor; auto.
  - apply Hv.
Qed.

Lemma V_E A v : V A v -> E A v.
Proof.
  intros Hv. destruct A; cbn in Hv.
  - exists v. subst. repeat split; constructor.
  - exists v. destruct Hv as [k ->].
    split; [constructor |]. split; [constructor | cbn; eauto].
  - exists v. destruct Hv as [a [b [-> [Ha Hb]]]].
    split; [constructor |]. split; [constructor; eapply V_value; eassumption |].
    cbn; eauto 6.
  - exists v. destruct Hv as [a [b [-> [Ha Hb]]]].
    split; [constructor |]. split; [constructor; eapply V_value; eassumption |].
    cbn; eauto 6.
  - exists v. split; [constructor |].
    destruct Hv as [[a [-> Ha]] | [b [-> Hb]]].
    + split; [constructor; eapply V_value; eassumption | cbn; eauto].
    + split; [constructor; eapply V_value; eassumption | cbn; eauto].
  - exists v. destruct Hv as [e [-> He]].
    split; [constructor |]. split; [constructor | cbn; eauto].
  - exists v. destruct Hv as [a [-> Ha]].
    split; [constructor |]. split; [constructor; eapply V_value; eassumption |].
    cbn; eauto.
  - destruct Hv as [Hv [w [Hw HA]]]. exists (ret w).
    assert (value w) by (eapply V_value; eassumption).
    split; [exact Hw |]. split; [constructor; assumption |].
    split; [constructor; assumption |].
    exists w. split; [constructor | exact HA].
Qed.

Lemma E_back A (t t' : tm) : step t t' -> E A t' -> E A t.
Proof.
  intros Hs [r [Hr HV]]. exists r.
  split; [econstructor; eassumption | exact HV].
Qed.

Lemma E_back_steps A (t t' : tm) : steps t t' -> E A t' -> E A t.
Proof.
  intros Hs [r [Hr HV]]. exists r.
  split; [eapply steps_trans; eassumption | exact HV].
Qed.

(** A computation in [E] reduces to the return of a value in [V]. *)
Lemma E_mon q A (t : tm) : E (TMon q A) t -> exists w, steps t (ret w) /\ V A w.
Proof.
  intros [r [Hs [Hr [_ [w [Hw HA]]]]]].
  exists w. split; [| exact HA].
  pose proof (steps_result _ _ Hr Hw) as ->. exact Hs.
Qed.

(** * Substitutions in the relation *)

(** A substitution of values, each in [V] at its variable's type. *)
Definition GV (G : ctx) (sigma : nat -> tm) : Prop :=
  (forall x, value (sigma x)) /\
  forall x A, nth_error G x = Some A -> V A (sigma x).

Lemma GV_cons G sigma A (w : tm) :
  GV G sigma -> V A w -> GV (A :: G) (scons w sigma).
Proof.
  intros [Hv H] Hw. split.
  - intros [|x]; [eapply V_value; eassumption | apply Hv].
  - intros [|x] B Hx; cbn in Hx.
    + injection Hx as <-. exact Hw.
    + exact (H x B Hx).
Qed.

End Reducibility.
