(** Syntax of NumFuzz, the sensitivity calculus for rounding error:
    types with a graded monad of rounding error, let-normal de Bruijn
    terms over a set of numbers and a signature of operations, the
    syntactic values and their decider, renaming and parallel
    substitution.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2, §3.1,
    Fig. 1, p. 7): unit, numbers, the cartesian product [×], the tensor
    [⊗], sums, the 1-sensitive functions [⊸], the scaling modality [!s]
    and the monad [M u], with constructors and eliminators applied to
    values only, but for the computation that a sequence binds, which
    `NumFuzz/Typing.v` lets be any term. The numbers [R] and the
    operation symbols [Ops] are parameters, as in the paper.
    Abstractions carry the type of their argument and boxes their grade,
    as in the paper's algorithmic rules (§6.1, Fig. 10, p. 26); the
    other terms are unannotated. Grades are the sensitivities of
    `Fuzz/Grade.v`, the nonnegative rationals with infinity, where the
    paper takes the nonnegative reals with infinity. De Bruijn indices
    (Indagationes Mathematicae 34, 1972) and the σ-calculus operations
    of Abadi, Cardelli, Curien and Lévy (Explicit Substitutions, JFP
    1991, the authors' version of 31 May 1991, §3.1, pp. 10–11: cons
    [a · s], shift and the lifting [1 · (s ∘ ↑)] of its rule Abs, here
    functions on indices rather than explicit substitutions), as in
    `Fuzz/Syntax.v`.

    System: NumFuzz. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import Bool.
From Loquat.Fuzz Require Import Grade.
From Loquat.LibRen Require Export Renamings.

(** * Types *)

(** [TWith A B] is the cartesian product [A × B], whose components
    share their context, and [TTensor A B] the tensor product, whose
    components split it. [TMon u A] holds computations that return an
    [A] with rounding error at most [u]. *)
Inductive ty : Type :=
| TUnit : ty
| TNum : ty
| TWith : ty -> ty -> ty
| TTensor : ty -> ty -> ty
| TSum : ty -> ty -> ty
| TArr : ty -> ty -> ty
| TBang : grade -> ty -> ty
| TMon : grade -> ty -> ty.

(** * Terms *)

Section Terms.

Context {R Ops : Type}.

(** One syntax holds the paper's values and terms; [value] below picks
    out the values, and typing asks for a value wherever the paper's
    grammar does, but in the first argument of [letbind]. [letpair v
    e] binds the first component of [v] as index 1 and the second as
    index 0 in [e]. [case v e f], [letbox v
    e], [letbind v f] and [letin e f] bind one variable in their last
    arguments. *)
Inductive tm : Type :=
| var : nat -> tm
| unit : tm
| const : R -> tm
| wpair : tm -> tm -> tm
| tpair : tm -> tm -> tm
| inl : tm -> tm
| inr : tm -> tm
| lam : ty -> tm -> tm
| box : grade -> tm -> tm
| rnd : tm -> tm
| ret : tm -> tm
| app : tm -> tm -> tm
| fst : tm -> tm
| snd : tm -> tm
| letpair : tm -> tm -> tm
| case : tm -> tm -> tm -> tm
| letbox : tm -> tm -> tm
| letbind : tm -> tm -> tm
| letin : tm -> tm -> tm
| op : Ops -> tm -> tm.

(** The values of Fig. 1. A rounding [rnd v], and a sequence
    [letbind (rnd v) f] that starts with one, are values: they stand
    for computations that have not run. *)
Inductive value : tm -> Prop :=
| v_var x : value (var x)
| v_unit : value unit
| v_const k : value (const k)
| v_wpair v w : value v -> value w -> value (wpair v w)
| v_tpair v w : value v -> value w -> value (tpair v w)
| v_inl v : value v -> value (inl v)
| v_inr v : value v -> value (inr v)
| v_lam A e : value (lam A e)
| v_box s v : value v -> value (box s v)
| v_rnd v : value v -> value (rnd v)
| v_ret v : value v -> value (ret v)
| v_bind_rnd v f : value v -> value (letbind (rnd v) f).

(** * Renaming *)

Fixpoint ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var x => var (xi x)
  | unit => unit
  | const k => const k
  | wpair v w => wpair (ren xi v) (ren xi w)
  | tpair v w => tpair (ren xi v) (ren xi w)
  | inl v => inl (ren xi v)
  | inr v => inr (ren xi v)
  | lam A e => lam A (ren (up_ren xi) e)
  | box s v => box s (ren xi v)
  | rnd v => rnd (ren xi v)
  | ret v => ret (ren xi v)
  | app v w => app (ren xi v) (ren xi w)
  | fst v => fst (ren xi v)
  | snd v => snd (ren xi v)
  | letpair v e => letpair (ren xi v) (ren (up_ren (up_ren xi)) e)
  | case v e f => case (ren xi v) (ren (up_ren xi) e) (ren (up_ren xi) f)
  | letbox v e => letbox (ren xi v) (ren (up_ren xi) e)
  | letbind v f => letbind (ren xi v) (ren (up_ren xi) f)
  | letin e f => letin (ren xi e) (ren (up_ren xi) f)
  | op o v => op o (ren xi v)
  end.

(** * Parallel substitution *)

Definition scons (u : tm) (sigma : nat -> tm) (x : nat) : tm :=
  match x with
  | O => u
  | S n => sigma n
  end.

Definition up (sigma : nat -> tm) : nat -> tm :=
  scons (var O) (fun n => ren S (sigma n)).

Fixpoint subst (sigma : nat -> tm) (t : tm) : tm :=
  match t with
  | var x => sigma x
  | unit => unit
  | const k => const k
  | wpair v w => wpair (subst sigma v) (subst sigma w)
  | tpair v w => tpair (subst sigma v) (subst sigma w)
  | inl v => inl (subst sigma v)
  | inr v => inr (subst sigma v)
  | lam A e => lam A (subst (up sigma) e)
  | box s v => box s (subst sigma v)
  | rnd v => rnd (subst sigma v)
  | ret v => ret (subst sigma v)
  | app v w => app (subst sigma v) (subst sigma w)
  | fst v => fst (subst sigma v)
  | snd v => snd (subst sigma v)
  | letpair v e => letpair (subst sigma v) (subst (up (up sigma)) e)
  | case v e f => case (subst sigma v) (subst (up sigma) e) (subst (up sigma) f)
  | letbox v e => letbox (subst sigma v) (subst (up sigma) e)
  | letbind v f => letbind (subst sigma v) (subst (up sigma) f)
  | letin e f => letin (subst sigma e) (subst (up sigma) f)
  | op o v => op o (subst sigma v)
  end.

Definition subst1 (u t : tm) : tm := subst (scons u var) t.

(** [subst2 v w t] puts [v] for index 1 and [w] for index 0. *)
Definition subst2 (v w t : tm) : tm := subst (scons w (scons v var)) t.

(** * Extensionality *)

(** Pointwise-equal arguments give equal results, without the
    functional extensionality axiom. *)

Lemma ren_ext t : forall xi zeta,
  (forall x, xi x = zeta x) -> ren xi t = ren zeta t.
Proof.
  induction t; intros xi zeta H; simpl; f_equal;
    auto using up_ren_ext.
Qed.

Lemma up_ext sigma tau :
  (forall x, sigma x = tau x) -> forall x, up sigma x = up tau x.
Proof. intros H [|n]; simpl; [reflexivity | now rewrite H]. Qed.

Lemma subst_ext t : forall sigma tau,
  (forall x, sigma x = tau x) -> subst sigma t = subst tau t.
Proof.
  induction t; intros sigma tau H; simpl; f_equal; auto using up_ext.
Qed.

(** * Values under renaming and substitution *)

Lemma value_ren xi v : value v -> value (ren xi v).
Proof. induction 1; simpl; constructor; auto. Qed.

(** Substituting values for variables keeps a value a value. *)
Lemma value_subst sigma v :
  (forall x, value (sigma x)) -> value v -> value (subst sigma v).
Proof. intros Hs. induction 1; simpl; try constructor; auto. Qed.

(** * Deciding values *)

Fixpoint is_value (t : tm) : bool :=
  match t with
  | var _ | unit | const _ | lam _ _ => true
  | wpair v w | tpair v w => is_value v && is_value w
  | inl v | inr v | box _ v | rnd v | ret v => is_value v
  | letbind (rnd v) _ => is_value v
  | _ => false
  end.

Lemma is_value_spec t : is_value t = true <-> value t.
Proof.
  split.
  - induction t; cbn; intros H; try discriminate;
      rewrite ?andb_true_iff in H;
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      try (constructor; auto; fail).
    destruct t1; try discriminate. specialize (IHt1 H).
    inversion IHt1; subst. constructor; assumption.
  - induction 1; cbn; rewrite ?andb_true_iff; auto.
Qed.

End Terms.

Arguments tm : clear implicits.

Example subst2_example (k1 k2 : nat) :
  @subst2 nat nat (const k1) (const k2)
    (tpair (var 1) (letbind (var 1) (ret (var 1))))
  = tpair (const k1) (letbind (const k1) (ret (const k2))).
Proof. reflexivity. Qed.
