(** Syntax of the λ-calculus with a cost monad: booleans, functions,
    and computations graded by the number of steps they may count, as
    de Bruijn terms with renaming and parallel substitution.

    Source: Written here, following the metalanguage of computational
    types of Moggi (Notions of Computation and Monads, Information and
    Computation 93(1), 1991, author's version, §3.1, Definition 3.7 and
    Tables 8 to 11, pp. 18–21), whose [[e]_T] and [let_T] are [ret] and
    [bind] here, with the monad graded by cost as in the annotated
    monad of Danielsson (Lightweight Semiformal Time Complexity Analysis
    for Purely Functional Data Structures, POPL 2008, author's version,
    §3, p. 3) and the parametric effect monads, since called graded
    monads, of Katsumata (Parametric Effect Monads and Semantics of
    Effect Systems, POPL 2014, published version, §2.2, Definition 2.2,
    p. 636), here over the preordered monoid of natural numbers with
    [<=], [0] and [+]. De Bruijn indices and the σ-calculus operations
    as in `STLC/Syntax.v`.

    System: Cost. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Export Renamings.

(** * Types and terms *)

(** [TM n A] is the type of computations that return an [A] after
    counting at most [n] steps. *)
Inductive ty : Type :=
| TBool : ty
| TArr : ty -> ty -> ty
| TM : nat -> ty -> ty.

(** [ret t] returns [t] at no cost; [bind A t u] runs [t] and passes
    its result, of type [A], to [u] as index 0; [tick t] counts one step
    and runs [t]. *)
Inductive tm : Type :=
| var : nat -> tm
| lam : ty -> tm -> tm
| app : tm -> tm -> tm
| tru : tm
| fls : tm
| ite : tm -> tm -> tm -> tm
| ret : tm -> tm
| bind : ty -> tm -> tm -> tm
| tick : tm -> tm.

(** * Renaming *)

Fixpoint ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var x => var (xi x)
  | lam A t => lam A (ren (up_ren xi) t)
  | app t u => app (ren xi t) (ren xi u)
  | tru => tru
  | fls => fls
  | ite c t e => ite (ren xi c) (ren xi t) (ren xi e)
  | ret t => ret (ren xi t)
  | bind A t u => bind A (ren xi t) (ren (up_ren xi) u)
  | tick t => tick (ren xi t)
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
  | lam A t => lam A (subst (up sigma) t)
  | app t u => app (subst sigma t) (subst sigma u)
  | tru => tru
  | fls => fls
  | ite c t e => ite (subst sigma c) (subst sigma t) (subst sigma e)
  | ret t => ret (subst sigma t)
  | bind A t u => bind A (subst sigma t) (subst (up sigma) u)
  | tick t => tick (subst sigma t)
  end.

Definition subst1 (u t : tm) : tm := subst (scons u var) t.

(** * Extensionality *)

(** Pointwise-equal arguments give equal results, without the
    functional extensionality axiom. *)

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

Example subst1_example :
  subst1 tru (bind TBool (ret (var 0)) (tick (ret (var 1))))
  = bind TBool (ret tru) (tick (ret tru)).
Proof. reflexivity. Qed.
