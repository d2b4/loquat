(** Syntax of the graded λ-calculus: types and de Bruijn terms carrying
    grades from a semiring, with renaming and parallel substitution.

    Source: Written here, following the graded λ-calculi of Orchard,
    Liepelt and Eades (Quantitative Program Reasoning with Graded Modal
    Types, ICFP 2019) and Atkey (Syntax and Semantics of Quantitative
    Type Theory, LICS 2018), with grades written on the abstraction and
    the application as in `graded-type-theory` (Abel, Danielsson and
    Eriksson, ICFP 2023), de Bruijn indices (Indagationes Mathematicae
    34, 1972) and the σ-calculus operations of Abadi, Cardelli, Curien
    and Lévy (Explicit Substitutions, JFP 1991).

    System: Graded. Layer: syntax.
    Dependencies: Graded.Semiring, Stdlib.

    License: MIT. *)

From Loquat.Graded Require Import Semiring.

Section Syntax.
Context {R : semiring}.

(** * Types and terms *)

(** [TArr r A B] takes an argument used as [r] says; [TBox r A] holds a
    value of [A] that may be used as [r] says. *)
Inductive ty : Type :=
| TUnit : ty
| TArr : R -> ty -> ty -> ty
| TBox : R -> ty -> ty.

(** The grade of a function is written on its abstraction and on each
    application, so that the usage judgment can read it without types.
    [letbox r t u] unboxes [t] and binds its contents in [u] at grade
    [r]. *)
Inductive tm : Type :=
| var : nat -> tm
| lam : R -> ty -> tm -> tm
| app : tm -> R -> tm -> tm
| unit : tm
| box : R -> tm -> tm
| letbox : R -> tm -> tm -> tm.

(** * Renaming *)

Definition up_ren (xi : nat -> nat) (x : nat) : nat :=
  match x with
  | 0 => 0
  | S n => S (xi n)
  end.

Fixpoint ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var x => var (xi x)
  | lam r A t => lam r A (ren (up_ren xi) t)
  | app t r u => app (ren xi t) r (ren xi u)
  | unit => unit
  | box r t => box r (ren xi t)
  | letbox r t u => letbox r (ren xi t) (ren (up_ren xi) u)
  end.

(** * Parallel substitution *)

Definition scons (u : tm) (sigma : nat -> tm) (x : nat) : tm :=
  match x with
  | 0 => u
  | S n => sigma n
  end.

Definition up (sigma : nat -> tm) : nat -> tm :=
  scons (var 0) (fun n => ren S (sigma n)).

Fixpoint subst (sigma : nat -> tm) (t : tm) : tm :=
  match t with
  | var x => sigma x
  | lam r A t => lam r A (subst (up sigma) t)
  | app t r u => app (subst sigma t) r (subst sigma u)
  | unit => unit
  | box r t => box r (subst sigma t)
  | letbox r t u => letbox r (subst sigma t) (subst (up sigma) u)
  end.

Definition subst1 (u t : tm) : tm := subst (scons u var) t.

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

End Syntax.

Example subst1_example (R : semiring) :
  subst1 (@unit R) (letbox gone (var 0) (app (var 0) gzero (var 1)))
  = letbox gone unit (app (var 0) gzero unit).
Proof. reflexivity. Qed.
