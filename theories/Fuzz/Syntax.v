(** Syntax of Fuzz: types and de Bruijn terms of the terminating core
    of the sensitivity calculus, with rational constants and addition,
    renaming and parallel substitution.

    Source: Written here, following the core of Fuzz in Reed and Pierce
    (Distance Makes the Types Grow Stronger, ICFP 2010, author's copy),
    Fig. 1 (p. 5) and §2.4 (p. 4): the base type of numbers, the
    1-sensitive functions [⊸], the tensor [⊗] and the scaling modality
    [!s], without type variables, recursive types, the unit, sums, [&]
    or the unrestricted [→], so without general recursion. Numbers are
    rationals rather than reals, as the standard library's reals rest
    on axioms, and their constants and addition are term formers, where
    the paper draws base types and constants from a signature. The
    scaling is written on [box] and [letbox], where the paper's [!e] and
    [let !x = e in e'] leave it to the type. De Bruijn indices and the σ-calculus
    operations as in `Graded/Syntax.v`.

    System: Fuzz. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import QArith.
From Loquat.Fuzz Require Import Grade.
From Loquat.LibRen Require Export Renamings.

(** * Types and terms *)

(** [TArr A B] is the type of 1-sensitive functions; an [s]-sensitive
    function has type [TArr (TBang s A) B]. *)
Inductive ty : Type :=
| TNum : ty
| TArr : ty -> ty -> ty
| TTensor : ty -> ty -> ty
| TBang : grade -> ty -> ty.

(** [letpair t u] binds the first component of [t] as index 1 and the
    second as index 0 in [u]. [letbox s t u] unboxes [t] and binds its
    contents in [u]. *)
Inductive tm : Type :=
| var : nat -> tm
| lam : ty -> tm -> tm
| app : tm -> tm -> tm
| pair : tm -> tm -> tm
| letpair : tm -> tm -> tm
| box : grade -> tm -> tm
| letbox : grade -> tm -> tm -> tm
| const : Q -> tm
| add : tm -> tm -> tm.

(** * Renaming *)

Fixpoint ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var x => var (xi x)
  | lam A t => lam A (ren (up_ren xi) t)
  | app t u => app (ren xi t) (ren xi u)
  | pair t u => pair (ren xi t) (ren xi u)
  | letpair t u => letpair (ren xi t) (ren (up_ren (up_ren xi)) u)
  | box s t => box s (ren xi t)
  | letbox s t u => letbox s (ren xi t) (ren (up_ren xi) u)
  | const q => const q
  | add t u => add (ren xi t) (ren xi u)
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
  | lam A t => lam A (subst (up sigma) t)
  | app t u => app (subst sigma t) (subst sigma u)
  | pair t u => pair (subst sigma t) (subst sigma u)
  | letpair t u => letpair (subst sigma t) (subst (up (up sigma)) u)
  | box s t => box s (subst sigma t)
  | letbox s t u => letbox s (subst sigma t) (subst (up sigma) u)
  | const q => const q
  | add t u => add (subst sigma t) (subst sigma u)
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

Example subst2_example :
  subst2 (const 1) (const 2) (add (var 1) (letbox gone (var 1) (var 1)))
  = add (const 1) (letbox gone (const 1) (const 2)).
Proof. reflexivity. Qed.
