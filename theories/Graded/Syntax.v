(** Syntax of the graded λ-calculus: types and de Bruijn terms carrying
    grades from a semiring, with renaming and parallel substitution.

    Source: Written here. The calculus is neither of the two it follows:
    its arrow carries a grade, as the function type [(x :π S) → T] of
    Atkey (Syntax and Semantics of Quantitative Type Theory, LICS 2018,
    the author's copy: §2.1.2, p. 3) does, not dependent here, and its
    box and unboxing are the promotion and the let of the GrMini
    calculus of Orchard, Liepelt and Eades (Quantitative Program
    Reasoning with Graded Modal Types, PACMPL 3 (ICFP), 2019,
    article 110: §3, p. 110:7), with the grade written on both terms,
    where GrMini writes it in the type [□r A] only; GrMini's linear
    arrow has no counterpart. The grade is written on the abstraction,
    as on Atkey's, which also carries the types, and on the application,
    as on both in `graded-type-theory` (Abel, Danielsson and Eriksson,
    PACMPL 7 (ICFP), 2023, article 220: Fig. 4, p. 220:13). De Bruijn
    indices (Indagationes Mathematicae 34, 1972) and the σ-calculus
    operations of Abadi, Cardelli, Curien and Lévy (Explicit
    Substitutions, JFP 1991, the authors' version of 31 May 1991, §3.1,
    pp. 10–11: cons [a · s], shift and the lifting [1 · (s ∘ ↑)] of its
    rule Abs, here functions on indices rather than explicit
    substitutions).

    System: Graded. Layer: syntax.

    License: MIT. *)

From Loquat.Graded Require Import Semiring.
From Loquat.LibRen Require Export Renamings.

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
