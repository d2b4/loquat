(** Syntax of the simply typed λ-calculus with booleans in scope-indexed
    form: a term of [tm n] has at most [n] free variables, which are the
    elements of [fin n], with renaming and parallel substitution between
    scopes.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, chapters 8 and 9, as `STLC/Syntax.v` does, with the
    well-scoped de Bruijn terms of Bird and Paterson (de Bruijn Notation
    as a Nested Datatype, JFP 9(1), 1999) and Altenkirch and Reus
    (Monadic Presentations of Lambda Terms Using Generalized Inductive
    Types, CSL 1999), the representation `graded-type-theory` uses, and
    the σ-calculus operations of Abadi, Cardelli, Curien and Lévy
    (Explicit Substitutions, JFP 1991, the authors' version of 31 May
    1991, §3.1, pp. 10–11: cons [a · s], shift and the lifting
    [1 · (s ∘ ↑)] of its rule Abs, here functions on indices rather than
    explicit substitutions). Unlike STLC's indices, which range over all
    of [nat], these are bounded by their scope, so an ill-scoped term
    cannot be written.

    System: STLC_Scoped. Layer: syntax.

    License: MIT. *)

(** * Types and variables *)

Inductive ty : Type :=
| TBool : ty
| TArr : ty -> ty -> ty.

(** [fin n] has [n] elements: [None] is index 0, the innermost binder,
    and [Some x] is the index after [x]. Defining it by recursion on
    [n], rather than as an inductive family, lets variables be matched
    without dependent pattern matching. *)
Fixpoint fin (n : nat) : Type :=
  match n with
  | 0 => Empty_set
  | S n => option (fin n)
  end.

(** Extend a function on [fin n] with a value for index 0. It extends
    substitutions and contexts alike. *)
Definition scons {n} {X : Type} (a : X) (f : fin n -> X) : fin (S n) -> X :=
  fun x => match x with
           | None => a
           | Some y => f y
           end.

Definition here {n} : fin (S n) := None.
Definition shift {n} : fin n -> fin (S n) := Some.

(** * Terms *)

(** The scope is a non-uniform parameter: the body of an abstraction
    lives in the next scope. *)
Inductive tm (n : nat) : Type :=
| var : fin n -> tm n
| lam : ty -> tm (S n) -> tm n
| app : tm n -> tm n -> tm n
| tru : tm n
| fls : tm n
| ite : tm n -> tm n -> tm n -> tm n.

Arguments var {n} x.
Arguments lam {n} A t.
Arguments app {n} t u.
Arguments tru {n}.
Arguments fls {n}.
Arguments ite {n} c t e.

(** * Renaming *)

(** Lift a renaming under one binder. *)
Definition up_ren {m n} (xi : fin m -> fin n) : fin (S m) -> fin (S n) :=
  scons here (fun x => shift (xi x)).

Fixpoint ren {m n} (xi : fin m -> fin n) (t : tm m) : tm n :=
  match t with
  | var x => var (xi x)
  | lam A t => lam A (ren (up_ren xi) t)
  | app t u => app (ren xi t) (ren xi u)
  | tru => tru
  | fls => fls
  | ite c t e => ite (ren xi c) (ren xi t) (ren xi e)
  end.

(** * Parallel substitution *)

(** Lift a substitution under one binder. *)
Definition up {m n} (sigma : fin m -> tm n) : fin (S m) -> tm (S n) :=
  scons (var here) (fun x => ren shift (sigma x)).

Fixpoint subst {m n} (sigma : fin m -> tm n) (t : tm m) : tm n :=
  match t with
  | var x => sigma x
  | lam A t => lam A (subst (up sigma) t)
  | app t u => app (subst sigma t) (subst sigma u)
  | tru => tru
  | fls => fls
  | ite c t e => ite (subst sigma c) (subst sigma t) (subst sigma e)
  end.

(** Substitute [u] for index 0. *)
Definition subst1 {n} (u : tm n) (t : tm (S n)) : tm n := subst (scons u var) t.

Example subst1_example :
  subst1 (n := 0) tru (app (var here) (lam TBool (var (shift here))))
  = app tru (lam TBool tru).
Proof. reflexivity. Qed.

(** A closed term cannot mention a variable: [fin 0] is empty. *)
Example closed_var_absurd (x : fin 0) : False.
Proof. destruct x. Qed.

(** * Extensionality *)

(** Renaming and substitution depend only on the values of their
    function arguments, so pointwise-equal arguments give equal results.
    This avoids the functional extensionality axiom. *)

Lemma scons_ext {n X} (a : X) (f g : fin n -> X) :
  (forall x, f x = g x) -> forall x, scons a f x = scons a g x.
Proof. intros H [x |]; simpl; auto. Qed.

Lemma up_ren_ext {m n} (xi zeta : fin m -> fin n) :
  (forall x, xi x = zeta x) -> forall x, up_ren xi x = up_ren zeta x.
Proof. intros H [x |]; simpl; [now rewrite H | reflexivity]. Qed.

Lemma ren_ext {m} (t : tm m) : forall n (xi zeta : fin m -> fin n),
  (forall x, xi x = zeta x) -> ren xi t = ren zeta t.
Proof.
  induction t; intros k xi zeta H; simpl; f_equal; auto using up_ren_ext.
Qed.

Lemma up_ext {m n} (sigma tau : fin m -> tm n) :
  (forall x, sigma x = tau x) -> forall x, up sigma x = up tau x.
Proof. intros H [x |]; simpl; [now rewrite H | reflexivity]. Qed.

Lemma subst_ext {m} (t : tm m) : forall n (sigma tau : fin m -> tm n),
  (forall x, sigma x = tau x) -> subst sigma t = subst tau t.
Proof.
  induction t; intros k sigma tau H; simpl; f_equal; auto using up_ext.
Qed.
