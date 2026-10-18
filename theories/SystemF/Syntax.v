(** Syntax of Church-style System F: types and terms with de Bruijn
    indices for both type and term variables, renaming and parallel
    substitution of each sort.

    Source: Written here, following Girard (Interprétation
    fonctionnelle et élimination des coupures de l'arithmétique d'ordre
    supérieur, thèse d'État, 1972) and Reynolds (Towards a Theory of
    Type Structure, Programming Symposium, LNCS 19, 1974), in the
    presentation of Pierce, Types and Programming Languages, 2002,
    chapter 23, with de Bruijn indices (Indagationes Mathematicae 34,
    1972) for both sorts of variable, as in the POPLmark challenge
    (Aydemir et al., TPHOLs 2005), and the σ-calculus operations of
    Abadi, Cardelli, Curien and Lévy (Explicit Substitutions, JFP
    1991).

    System: SystemF. Layer: syntax.
    Dependencies: Stdlib.

    License: MIT. *)

(** * Types *)

(** [TAll A] binds type variable 0 in [A]. *)
Inductive ty : Type :=
| TVar : nat -> ty
| TArr : ty -> ty -> ty
| TAll : ty -> ty.

(** Lift a renaming under one binder; used for both sorts. *)
Definition up_ren (xi : nat -> nat) (x : nat) : nat :=
  match x with
  | 0 => 0
  | S n => S (xi n)
  end.

(** Extend a substitution of either sort with a value for index 0. *)
Definition scons {X : Type} (u : X) (f : nat -> X) (x : nat) : X :=
  match x with
  | 0 => u
  | S n => f n
  end.

Fixpoint ren_ty (xi : nat -> nat) (A : ty) : ty :=
  match A with
  | TVar n => TVar (xi n)
  | TArr A B => TArr (ren_ty xi A) (ren_ty xi B)
  | TAll A => TAll (ren_ty (up_ren xi) A)
  end.

Definition up_ty (s : nat -> ty) : nat -> ty :=
  scons (TVar 0) (fun n => ren_ty S (s n)).

Fixpoint subst_ty (s : nat -> ty) (A : ty) : ty :=
  match A with
  | TVar n => s n
  | TArr A B => TArr (subst_ty s A) (subst_ty s B)
  | TAll A => TAll (subst_ty (up_ty s) A)
  end.

(** Substitute [B] for type variable 0. *)
Definition subst1_ty (B A : ty) : ty := subst_ty (scons B TVar) A.

(** * Terms *)

(** [lam A t] binds term variable 0 in [t]; [tlam t] binds type
    variable 0 in [t]; [tapp t A] instantiates [t] at [A]. *)
Inductive tm : Type :=
| var : nat -> tm
| lam : ty -> tm -> tm
| app : tm -> tm -> tm
| tlam : tm -> tm
| tapp : tm -> ty -> tm.

(** ** Type substitution in terms *)

Fixpoint subst_tm_ty (s : nat -> ty) (t : tm) : tm :=
  match t with
  | var x => var x
  | lam A t => lam (subst_ty s A) (subst_tm_ty s t)
  | app t u => app (subst_tm_ty s t) (subst_tm_ty s u)
  | tlam t => tlam (subst_tm_ty (up_ty s) t)
  | tapp t A => tapp (subst_tm_ty s t) (subst_ty s A)
  end.

(** Shift the free type variables of a term up by one. *)
Definition shift_tm_ty (t : tm) : tm := subst_tm_ty (fun n => TVar (S n)) t.

(** Substitute [B] for type variable 0 in a term. *)
Definition subst1_tm_ty (B : ty) (t : tm) : tm := subst_tm_ty (scons B TVar) t.

(** ** Term renaming and substitution *)

Fixpoint ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var x => var (xi x)
  | lam A t => lam A (ren (up_ren xi) t)
  | app t u => app (ren xi t) (ren xi u)
  | tlam t => tlam (ren xi t)
  | tapp t A => tapp (ren xi t) A
  end.

(** Lift a term substitution under a term binder. *)
Definition up (sigma : nat -> tm) : nat -> tm :=
  scons (var 0) (fun n => ren S (sigma n)).

(** Lift a term substitution under a type binder: the terms substituted
    must see one more type variable. *)
Definition up_tm (sigma : nat -> tm) : nat -> tm :=
  fun n => shift_tm_ty (sigma n).

Fixpoint subst (sigma : nat -> tm) (t : tm) : tm :=
  match t with
  | var x => sigma x
  | lam A t => lam A (subst (up sigma) t)
  | app t u => app (subst sigma t) (subst sigma u)
  | tlam t => tlam (subst (up_tm sigma) t)
  | tapp t A => tapp (subst sigma t) A
  end.

(** Substitute [u] for term variable 0. *)
Definition subst1 (u t : tm) : tm := subst (scons u var) t.

Example subst1_ty_example :
  subst1_ty (TVar 3) (TAll (TArr (TVar 0) (TVar 1)))
  = TAll (TArr (TVar 0) (TVar 4)).
Proof. reflexivity. Qed.

Example subst1_example :
  subst1 (tlam (var 0)) (tlam (app (var 0) (var 1)))
  = tlam (app (tlam (var 0)) (var 0)).
Proof. reflexivity. Qed.

(** * Extensionality *)

(** Each operation depends only on the values of its function argument,
    so pointwise-equal arguments give equal results. This avoids the
    functional extensionality axiom. *)

Lemma up_ren_ext xi zeta :
  (forall x, xi x = zeta x) -> forall x, up_ren xi x = up_ren zeta x.
Proof. intros H [|n]; simpl; congruence. Qed.

Lemma ren_ty_ext A : forall xi zeta,
  (forall x, xi x = zeta x) -> ren_ty xi A = ren_ty zeta A.
Proof.
  induction A; intros xi zeta H; simpl; f_equal; auto using up_ren_ext.
Qed.

Lemma up_ty_ext s s' :
  (forall x, s x = s' x) -> forall x, up_ty s x = up_ty s' x.
Proof. intros H [|n]; simpl; [reflexivity | now rewrite H]. Qed.

Lemma subst_ty_ext A : forall s s',
  (forall x, s x = s' x) -> subst_ty s A = subst_ty s' A.
Proof.
  induction A; intros s s' H; simpl; f_equal; auto using up_ty_ext.
Qed.

Lemma subst_tm_ty_ext t : forall s s',
  (forall x, s x = s' x) -> subst_tm_ty s t = subst_tm_ty s' t.
Proof.
  induction t; intros s s' H; simpl; f_equal;
    auto using subst_ty_ext, up_ty_ext.
Qed.

Lemma ren_ext t : forall xi zeta,
  (forall x, xi x = zeta x) -> ren xi t = ren zeta t.
Proof.
  induction t; intros xi zeta H; simpl; f_equal; auto using up_ren_ext.
Qed.

Lemma subst_ext t : forall sigma tau,
  (forall x, sigma x = tau x) -> subst sigma t = subst tau t.
Proof.
  induction t; intros sigma tau H; simpl; f_equal; auto.
  - apply IHt. intros [|n]; simpl; [reflexivity | now rewrite H].
  - apply IHt. intros n. unfold up_tm. now rewrite H.
Qed.
