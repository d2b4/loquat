(** Intrinsically typed syntax of the simply typed λ-calculus with
    booleans: terms indexed by their context and type, with renaming and
    parallel substitution that preserve types by construction.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, chapters 8 and 9, as `STLC/Syntax.v` does, with the
    typed de Bruijn terms of Altenkirch and Reus (Monadic Presentations
    of Lambda Terms Using Generalized Inductive Types, CSL 1999) and of
    Benton, Hur, Kennedy and McBride (Strongly Typed Term
    Representations in Coq, JAR 49(2), 2012), and the σ-calculus
    operations of Abadi, Cardelli, Curien and Lévy (Explicit
    Substitutions, JFP 1991, the authors' version of 31 May 1991, §3.1,
    pp. 10–11: cons [a · s], shift and the lifting [1 · (s ∘ ↑)] of its
    rule Abs, here functions on indices rather than explicit
    substitutions).

    System: STLC_Intrinsic. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** * Types, contexts and variables *)

Inductive ty : Type :=
| TBool : ty
| TArr : ty -> ty -> ty.

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality. Defined. (* computes: a decider, run by reduction *)

Definition ctx := list ty.

(** [idx G A] is the type of variables of type [A] in [G]: index 0 is
    the innermost binder, and is a variable of type [A] when the
    binder's type equals [A]. Defining [idx] by recursion on the
    context, rather than as an inductive family, lets renaming and
    substitution match on variables without dependent pattern
    matching. *)
Fixpoint idx (G : ctx) (A : ty) : Type :=
  match G with
  | [] => Empty_set
  | B :: G => ((B = A) + idx G A)%type
  end.

Definition here {G A} : idx (A :: G) A := inl eq_refl.
Definition there {G A B} (x : idx G A) : idx (B :: G) A := inr x.

(** * Terms *)

(** A term of type [A] in context [G]. There is no separate typing
    judgment: only well-typed terms can be written. *)
Inductive tm (G : ctx) : ty -> Type :=
| var A : idx G A -> tm G A
| lam A B : tm (A :: G) B -> tm G (TArr A B)
| app A B : tm G (TArr A B) -> tm G A -> tm G B
| tru : tm G TBool
| fls : tm G TBool
| ite A : tm G TBool -> tm G A -> tm G A -> tm G A.

Arguments var {G A} x.
Arguments lam {G A B} t.
Arguments app {G A B} t u.
Arguments tru {G}.
Arguments fls {G}.
Arguments ite {G A} c t e.

(** Boolean negation. *)
Definition neg : tm [] (TArr TBool TBool) := lam (ite (var here) fls tru).

(** * Renaming *)

(** A renaming sends each variable of [G] to a variable of [D] of the
    same type. *)
Definition renaming (G D : ctx) : Type := forall A, idx G A -> idx D A.

(** Lift a renaming under one binder. *)
Definition up_ren {G D B} (xi : renaming G D) : renaming (B :: G) (B :: D) :=
  fun A x =>
    match x with
    | inl e => inl e
    | inr y => inr (xi A y)
    end.

Definition shift {G B} : renaming G (B :: G) := fun A x => inr x.

Fixpoint ren {G D} (xi : renaming G D) {A} (t : tm G A) : tm D A :=
  match t with
  | var x => var (xi _ x)
  | lam t => lam (ren (up_ren xi) t)
  | app t u => app (ren xi t) (ren xi u)
  | tru => tru
  | fls => fls
  | ite c t e => ite (ren xi c) (ren xi t) (ren xi e)
  end.

(** * Parallel substitution *)

(** A substitution sends each variable of [G] to a term in [D] of the
    same type. *)
Definition substitution (G D : ctx) : Type := forall A, idx G A -> tm D A.

Definition ids {G} : substitution G G := fun A x => var x.

(** Extend a substitution with a term for index 0. *)
Definition scons {G D B} (u : tm D B) (sigma : substitution G D)
  : substitution (B :: G) D :=
  fun A x =>
    match x with
    | inl e => eq_rect B (tm D) u A e
    | inr y => sigma A y
    end.

(** Lift a substitution under one binder. *)
Definition up {G D B} (sigma : substitution G D)
  : substitution (B :: G) (B :: D) :=
  fun A x =>
    match x with
    | inl e => var (inl e : idx (B :: D) A)
    | inr y => ren shift (sigma A y)
    end.

Fixpoint subst {G D} (sigma : substitution G D) {A} (t : tm G A) : tm D A :=
  match t with
  | var x => sigma _ x
  | lam t => lam (subst (up sigma) t)
  | app t u => app (subst sigma t) (subst sigma u)
  | tru => tru
  | fls => fls
  | ite c t e => ite (subst sigma c) (subst sigma t) (subst sigma e)
  end.

(** Substitute [u] for index 0. *)
Definition subst1 {G A B} (u : tm G A) (t : tm (A :: G) B) : tm G B :=
  subst (scons u ids) t.

Example subst1_example :
  subst1 tru (ite (var here) (var here) fls) = ite tru tru (fls : tm [] _).
Proof. reflexivity. Qed.

(** * Extensionality *)

(** Renaming and substitution depend only on the values of their
    function arguments, so pointwise-equal arguments give equal results.
    This avoids the functional extensionality axiom. *)

Lemma up_ren_ext {G D B} (xi zeta : renaming G D) :
  (forall A x, xi A x = zeta A x) ->
  forall A x, @up_ren G D B xi A x = up_ren zeta A x.
Proof. intros H A [e | y]; simpl; congruence. Qed.

Lemma ren_ext {G A} (t : tm G A) : forall D (xi zeta : renaming G D),
  (forall A x, xi A x = zeta A x) -> ren xi t = ren zeta t.
Proof.
  induction t; intros D xi zeta H; simpl; f_equal; auto using up_ren_ext.
Qed.

Lemma up_ext {G D B} (sigma tau : substitution G D) :
  (forall A x, sigma A x = tau A x) ->
  forall A x, @up G D B sigma A x = up tau A x.
Proof. intros H A [e | y]; simpl; [reflexivity | now rewrite H]. Qed.

Lemma subst_ext {G A} (t : tm G A) : forall D (sigma tau : substitution G D),
  (forall A x, sigma A x = tau A x) -> subst sigma t = subst tau t.
Proof.
  induction t; intros D sigma tau H; simpl; f_equal; auto using up_ext.
Qed.
