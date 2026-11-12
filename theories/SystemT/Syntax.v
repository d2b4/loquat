(** Syntax of Gödel's System T with products and sums: types, de Bruijn
    terms, renaming and parallel substitution.

    Source: Written here, following Gödel (Über eine bisher noch nicht
    benützte Erweiterung des finiten Standpunktes, Dialectica 12, 1958)
    in the presentation of Harper, Practical Foundations for Programming
    Languages, 2nd ed., 2016 (the author's abbreviated online edition),
    chapters 9 to 11 (pp. 73–96), without its unit and void types and
    departing from it as said below, with the nameless terms of de
    Bruijn (Lambda Calculus Notation with Nameless Dummies, Indagationes
    Mathematicae 34, 1972) and the σ-calculus operations of Abadi,
    Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991, the
    authors' version of 31 May 1991, §3.1, pp. 10–11: cons [a · s],
    shift and the lifting [1 · (s ∘ ↑)] of its rule Abs, here functions
    on indices rather than explicit substitutions). Every term
    synthesizes its type: the recursor [nrec z s n] takes its step
    function as one term, of type [TArr TNat (TArr A A)], where the
    book's [rec] binds the predecessor and the result (p. 73), and each
    injection carries the type of the other summand, where the book's
    carries both (p. 90).

    System: SystemT. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Export Renamings.

(** * Types and terms *)

Inductive ty : Type :=
| TNat : ty
| TArr : ty -> ty -> ty
| TProd : ty -> ty -> ty
| TSum : ty -> ty -> ty.

(** Names avoid the Stdlib constructors [pair], [inl], [inr] and the
    projections [fst], [snd]. The injections carry the type of the other
    summand, and [nrec z s n] takes its step function [s] as a term of
    type [TArr TNat (TArr A A)]; each branch of [cse] binds one
    variable. *)
Inductive tm : Type :=
| var : nat -> tm
| lam : ty -> tm -> tm
| app : tm -> tm -> tm
| tup : tm -> tm -> tm
| prj1 : tm -> tm
| prj2 : tm -> tm
| inj1 : ty -> tm -> tm
| inj2 : ty -> tm -> tm
| cse : tm -> tm -> tm -> tm
| zro : tm
| suc : tm -> tm
| nrec : tm -> tm -> tm -> tm.

(** * Renaming *)

Fixpoint ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var x => var (xi x)
  | lam A t => lam A (ren (up_ren xi) t)
  | app t u => app (ren xi t) (ren xi u)
  | tup t u => tup (ren xi t) (ren xi u)
  | prj1 t => prj1 (ren xi t)
  | prj2 t => prj2 (ren xi t)
  | inj1 B t => inj1 B (ren xi t)
  | inj2 A t => inj2 A (ren xi t)
  | cse t u1 u2 => cse (ren xi t) (ren (up_ren xi) u1) (ren (up_ren xi) u2)
  | zro => zro
  | suc t => suc (ren xi t)
  | nrec z s n => nrec (ren xi z) (ren xi s) (ren xi n)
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
  | tup t u => tup (subst sigma t) (subst sigma u)
  | prj1 t => prj1 (subst sigma t)
  | prj2 t => prj2 (subst sigma t)
  | inj1 B t => inj1 B (subst sigma t)
  | inj2 A t => inj2 A (subst sigma t)
  | cse t u1 u2 =>
      cse (subst sigma t) (subst (up sigma) u1) (subst (up sigma) u2)
  | zro => zro
  | suc t => suc (subst sigma t)
  | nrec z s n => nrec (subst sigma z) (subst sigma s) (subst sigma n)
  end.

(** Substitute [u] for index 0 and shift the rest down. *)
Definition subst1 (u : tm) (t : tm) : tm := subst (scons u var) t.

Example subst1_example :
  subst1 zro (cse (var 0) (tup (var 0) (var 1)) (var 1))
  = cse zro (tup (var 0) zro) zro.
Proof. reflexivity. Qed.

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
