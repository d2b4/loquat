(** Syntax of the multiplicative linear λ-calculus: types, de Bruijn
    terms, renaming and parallel substitution, and the shift and
    substitution at a given index that the stability lemmas use.

    Source: Written here, following the term assignment for
    multiplicative intuitionistic linear logic (Girard, Linear Logic,
    TCS 50, 1987; Abramsky, Computational Interpretations of Linear
    Logic, TCS 111, 1993) in the presentation of Walker, Substructural
    Type Systems, in Pierce (ed.), Advanced Topics in Types and
    Programming Languages, 2005, chapter 1, with de Bruijn indices
    (Indagationes Mathematicae 34, 1972) and the σ-calculus operations
    of Abadi, Cardelli, Curien and Lévy (Explicit Substitutions, JFP
    1991).

    System: Linear. Layer: syntax.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.

(** * Types and terms *)

Inductive ty : Type :=
| TUnit : ty
| TLolli : ty -> ty -> ty
| TTensor : ty -> ty -> ty.

(** [letu t u] consumes the unit [t] and continues with [u]. [letp t u]
    splits the pair [t], binding its first component to index 1 and its
    second to index 0 in [u]. *)
Inductive tm : Type :=
| var : nat -> tm
| lam : ty -> tm -> tm
| app : tm -> tm -> tm
| unit : tm
| letu : tm -> tm -> tm
| pair : tm -> tm -> tm
| letp : tm -> tm -> tm.

(** * Renaming *)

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
  | unit => unit
  | letu t u => letu (ren xi t) (ren xi u)
  | pair t u => pair (ren xi t) (ren xi u)
  | letp t u => letp (ren xi t) (ren (up_ren (up_ren xi)) u)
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
  | unit => unit
  | letu t u => letu (subst sigma t) (subst sigma u)
  | pair t u => pair (subst sigma t) (subst sigma u)
  | letp t u => letp (subst sigma t) (subst (up (up sigma)) u)
  end.

Definition subst1 (u t : tm) : tm := subst (scons u var) t.

(** Substitute [v] for index 1 and [w] for index 0. *)
Definition subst2 (v w t : tm) : tm := subst (scons w (scons v var)) t.

Example subst2_example :
  subst2 unit (lam TUnit (var 0)) (pair (var 1) (var 0))
  = pair unit (lam TUnit (var 0)).
Proof. reflexivity. Qed.

(** * Operations at an index *)

(** [shift_at k] opens a gap at index [k]; [subst_at k v] fills index
    [k] with [v] and closes the gap. *)
Definition shift_at (k x : nat) : nat := if x <? k then x else S x.

Definition subst_at (k : nat) (v : tm) (x : nat) : tm :=
  match Nat.compare x k with
  | Lt => var x
  | Eq => v
  | Gt => var (pred x)
  end.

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

(** * Lifting the operations at an index *)

Lemma up_ren_shift_at k x : up_ren (shift_at k) x = shift_at (S k) x.
Proof.
  destruct x as [|x]; [reflexivity |]. unfold shift_at; simpl up_ren.
  destruct (Nat.ltb_spec x k), (Nat.ltb_spec (S x) (S k)); lia.
Qed.

Lemma shift_at_0 x : shift_at 0 x = S x.
Proof. reflexivity. Qed.

Lemma up_subst_at k v x :
  up (subst_at k v) x = subst_at (S k) (ren S v) x.
Proof.
  destruct x as [|x]; [reflexivity |]. unfold up, subst_at; simpl.
  destruct (Nat.compare x k) eqn:E; [reflexivity | reflexivity |].
  apply Nat.compare_gt_iff in E. destruct x; [inversion E | reflexivity].
Qed.

Lemma subst_at_0 v x : subst_at 0 v x = scons v var x.
Proof. destruct x; reflexivity. Qed.
