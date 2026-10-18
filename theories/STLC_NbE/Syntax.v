(** Syntax of the simply typed λ-calculus with booleans, for the
    variant normalized by evaluation: types, de Bruijn terms, renaming
    and parallel substitution, as in `STLC/Syntax.v`.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, chapters 8 and 9, with the nameless terms of de
    Bruijn (Lambda Calculus Notation with Nameless Dummies, Indagationes
    Mathematicae 34, 1972) as presented in TAPL chapter 6, and the
    σ-calculus operations of Abadi, Cardelli, Curien and Lévy (Explicit
    Substitutions, JFP 1991).

    System: STLC_NbE. Layer: syntax.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.

(** * Types and terms *)

Inductive ty : Type :=
| TBool : ty
| TArr : ty -> ty -> ty.

Inductive tm : Type :=
| var : nat -> tm
| lam : ty -> tm -> tm
| app : tm -> tm -> tm
| tru : tm
| fls : tm
| ite : tm -> tm -> tm -> tm.

(** * Renaming *)

(** Lift a renaming under one binder. *)
Definition up_ren (xi : nat -> nat) (x : nat) : nat :=
  match x with
  | 0 => 0
  | S n => S (xi n)
  end.

Fixpoint ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var x => var (xi x)
  | lam A t => lam A (ren (up_ren xi) t)
  | app t u => app (ren xi t) (ren xi u)
  | tru => tru
  | fls => fls
  | ite c t e => ite (ren xi c) (ren xi t) (ren xi e)
  end.

(** * Parallel substitution *)

(** Extend a substitution with a term for index 0. *)
Definition scons (u : tm) (sigma : nat -> tm) (x : nat) : tm :=
  match x with
  | 0 => u
  | S n => sigma n
  end.

(** Lift a substitution under one binder. *)
Definition up (sigma : nat -> tm) : nat -> tm :=
  scons (var 0) (fun n => ren S (sigma n)).

Fixpoint subst (sigma : nat -> tm) (t : tm) : tm :=
  match t with
  | var x => sigma x
  | lam A t => lam A (subst (up sigma) t)
  | app t u => app (subst sigma t) (subst sigma u)
  | tru => tru
  | fls => fls
  | ite c t e => ite (subst sigma c) (subst sigma t) (subst sigma e)
  end.

(** Substitute [u] for index 0 and shift the rest down. *)
Definition subst1 (u : tm) (t : tm) : tm := subst (scons u var) t.

Example subst1_example :
  subst1 tru (app (var 0) (lam TBool (var 1))) = app tru (lam TBool tru).
Proof. reflexivity. Qed.

(** * Extensionality *)

(** Renaming and substitution depend only on the values of their
    function arguments, so pointwise-equal arguments give equal results.
    This avoids the functional extensionality axiom. *)

Lemma up_ren_ext xi zeta :
  (forall x, xi x = zeta x) -> forall x, up_ren xi x = up_ren zeta x.
Proof. intros H [|n]; simpl; congruence. Qed.

Lemma ren_ext t : forall xi zeta,
  (forall x, xi x = zeta x) -> ren xi t = ren zeta t.
Proof.
  induction t; intros xi zeta H; simpl; f_equal; auto using up_ren_ext.
Qed.

Lemma up_ext sigma tau :
  (forall x, sigma x = tau x) -> forall x, up sigma x = up tau x.
Proof. intros H [|n]; simpl; [reflexivity | now rewrite H]. Qed.

Lemma subst_ext t : forall sigma tau,
  (forall x, sigma x = tau x) -> subst sigma t = subst tau t.
Proof.
  induction t; intros sigma tau H; simpl; f_equal; auto using up_ext.
Qed.
