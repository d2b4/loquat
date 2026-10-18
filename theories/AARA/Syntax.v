(** Syntax of a first-order language for amortized resource analysis:
    booleans, pairs and lists whose type carries a potential per
    element, calls to a signature of functions, and [tick], as de
    Bruijn terms with renaming, substitution and the operations at an
    index that substitute for one variable.

    Source: Written here, following the first-order language of Hofmann
    and Jost (Static Prediction of Heap Space Usage for First-Order
    Functional Programs, POPL 2003) and its linear potential as
    presented by Hoffmann, Aehlig and Hofmann (Multivariate Amortized
    Resource Analysis, POPL 2011), with general terms in place of
    let-normal form, and the de Bruijn operations of `Linear/Syntax.v`.

    System: AARA. Layer: syntax.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.

(** * Types and terms *)

(** [TList p A]: lists of [A] carrying [p] units of potential for each
    element. *)
Inductive ty : Type :=
| TUnit : ty
| TBool : ty
| TPair : ty -> ty -> ty
| TList : nat -> ty -> ty.

(** [matchp A B t u] takes apart a pair of type [TPair A B], binding
    the first component as index 1 and the second as index 0 in [u];
    [matchl p A t u v] takes apart a list of type [TList p A],
    continuing with [u] on the empty list, and with [v] on a cons, with
    the head as index 1 and the tail as index 0; [letin A t u] binds [t]
    of type [A]. The annotations make type checking a finite search.
    [call f t] calls function [f] of the signature, and [tick n] costs
    [n]. *)
Inductive tm : Type :=
| var : nat -> tm
| unit : tm
| tt : tm
| ff : tm
| pair : tm -> tm -> tm
| nil : tm
| cons : tm -> tm -> tm
| ite : tm -> tm -> tm -> tm
| matchp : ty -> ty -> tm -> tm -> tm
| matchl : nat -> ty -> tm -> tm -> tm -> tm
| letin : ty -> tm -> tm -> tm
| call : nat -> tm -> tm
| tick : nat -> tm.

(** * Renaming and substitution *)

Definition up_ren (xi : nat -> nat) (x : nat) : nat :=
  match x with
  | 0 => 0
  | S n => S (xi n)
  end.

Fixpoint ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var x => var (xi x)
  | unit => unit
  | tt => tt
  | ff => ff
  | pair t u => pair (ren xi t) (ren xi u)
  | nil => nil
  | cons t u => cons (ren xi t) (ren xi u)
  | ite c t e => ite (ren xi c) (ren xi t) (ren xi e)
  | matchp A B t u => matchp A B (ren xi t) (ren (up_ren (up_ren xi)) u)
  | matchl p A t u v =>
      matchl p A (ren xi t) (ren xi u) (ren (up_ren (up_ren xi)) v)
  | letin A t u => letin A (ren xi t) (ren (up_ren xi) u)
  | call f t => call f (ren xi t)
  | tick n => tick n
  end.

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
  | unit => unit
  | tt => tt
  | ff => ff
  | pair t u => pair (subst sigma t) (subst sigma u)
  | nil => nil
  | cons t u => cons (subst sigma t) (subst sigma u)
  | ite c t e => ite (subst sigma c) (subst sigma t) (subst sigma e)
  | matchp A B t u => matchp A B (subst sigma t) (subst (up (up sigma)) u)
  | matchl p A t u v =>
      matchl p A (subst sigma t) (subst sigma u) (subst (up (up sigma)) v)
  | letin A t u => letin A (subst sigma t) (subst (up sigma) u)
  | call f t => call f (subst sigma t)
  | tick n => tick n
  end.

Definition subst1 (u t : tm) : tm := subst (scons u var) t.

(** * Extensionality *)

Lemma up_ren_ext xi zeta :
  (forall x, xi x = zeta x) -> forall x, up_ren xi x = up_ren zeta x.
Proof. intros H [|n]; simpl; congruence. Qed.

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

(** * Substituting for one variable *)

(** [subst_at k v] puts [v] for index [k] and lowers the indices above
    it. *)
Definition subst_at (k : nat) (v : tm) (y : nat) : tm :=
  match Nat.compare y k with
  | Lt => var y
  | Eq => v
  | Gt => var (pred y)
  end.

Lemma subst_at_0 v y : subst_at 0 v y = scons v var y.
Proof. destruct y; reflexivity. Qed.

Lemma up_subst_at k v y : up (subst_at k v) y = subst_at (S k) (ren S v) y.
Proof.
  destruct y as [|y]; [reflexivity |]. unfold up, subst_at; simpl.
  destruct (Nat.compare y k) eqn:E; [reflexivity | reflexivity |].
  apply Nat.compare_gt_iff in E. destruct y; [inversion E | reflexivity].
Qed.

Example subst1_example :
  subst1 nil (matchl 1 TUnit (var 0) tt (letin TUnit (tick 1) (call 0 (var 1))))
  = matchl 1 TUnit nil tt (letin TUnit (tick 1) (call 0 (var 1))).
Proof. reflexivity. Qed.
