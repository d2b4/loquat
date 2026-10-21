(** The domain of normalization by evaluation for C1b and C1b-SNe: the
    shapes of types, readings of terms and types at one stage, values
    Kripke over substitutions of dimensions, renaming of the term
    variables of a reading, reflection of neutral terms, [if] on a
    reading, and readback of values as normal forms.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §5,
    and Sterling and Angiuli, Normalization for Cubical Type Theory,
    arXiv 2101.11479v2, Fig. 6, as the header of CartesianPaths_SNe's
    Evaluation.v says, where this domain was first written. It depends
    only on the syntax, so that each system's evaluation extends it.
    Departures from C1b-SNe's first version:
    - The motive of C1b's [if] binds a term variable, so readings and
      values are renamed ([rd_ren], [vren], [tren]) to be read under the
      binder, where [vvar0] is the bound variable.
    - The names [econs], [tval] and [readback] replace C1b-SNe's
      [vcons], [sty] and [reify], which C1b's Model.v and Reflection.v
      use for other things.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Syntax.
Import ListNotations.

(** * Shapes *)

(** The shape of a type: the nesting of its path types. *)
Inductive shape : Type :=
| SBool : shape
| SPath : shape -> shape.

Fixpoint shape_of (A : ty) : shape :=
  match A with
  | TBool => SBool
  | TPath A _ _ => SPath (shape_of A)
  end.

Lemma shape_of_dsubst sigma A : shape_of (ty_dsubst sigma A) = shape_of A.
Proof. revert sigma; induction A; intros sigma; simpl; f_equal; auto. Qed.

Lemma shape_of_ren xi A : shape_of (ty_ren xi A) = shape_of A.
Proof. induction A; simpl; f_equal; auto. Qed.

Lemma shape_of_subst tau A : shape_of (ty_subst tau A) = shape_of A.
Proof. revert tau; induction A; intros tau; simpl; f_equal; auto. Qed.

(** * Readings *)

(** The reading of a term at one stage. *)
Inductive rd : Type :=
| RNf : tm -> rd
| RPath : (dim -> rd) -> rd.

(** The reading of a type at one stage: its line, as a function of a
    dimension term, and the readings of its endpoints. *)
Inductive rty : Type :=
| RTBool : rty
| RTPath : (dim -> rty) -> rd -> rd -> rty.

Fixpoint req (a b : rd) : Prop :=
  match a, b with
  | RNf t, RNf t' => t = t'
  | RPath f, RPath g => forall r, req (f r) (g r)
  | _, _ => False
  end.

Fixpoint rteq (A B : rty) : Prop :=
  match A, B with
  | RTBool, RTBool => True
  | RTPath L e0 e1, RTPath L' e0' e1' =>
      (forall r, rteq (L r) (L' r)) /\ req e0 e0' /\ req e1 e1'
  | _, _ => False
  end.

Definition rapp (a : rd) (r : dim) : rd :=
  match a with
  | RPath f => f r
  | RNf t => RNf (papp t r)
  end.

Definition rline (A : rty) (r : dim) : rty :=
  match A with RTPath L _ _ => L r | RTBool => RTBool end.

Definition rend0 (A : rty) : rd :=
  match A with RTPath _ e0 _ => e0 | RTBool => RNf abort end.

Definition rend1 (A : rty) : rd :=
  match A with RTPath _ _ e1 => e1 | RTBool => RNf abort end.

Definition rnf (a : rd) : tm := match a with RNf t => t | RPath _ => abort end.

(** Renaming of the term variables of a reading. *)
Fixpoint rd_ren (xi : nat -> nat) (a : rd) : rd :=
  match a with
  | RNf t => RNf (tm_ren xi t)
  | RPath f => RPath (fun r => rd_ren xi (f r))
  end.

Fixpoint rty_ren (xi : nat -> nat) (A : rty) : rty :=
  match A with
  | RTBool => RTBool
  | RTPath L e0 e1 => RTPath (fun r => rty_ren xi (L r)) (rd_ren xi e0) (rd_ren xi e1)
  end.

(** A neutral [e] read at a type: at a path type, its application to
    [0] or [1] is the endpoint, and to a variable a neutral again. *)
Fixpoint rreflect (A : rty) (e : tm) : rd :=
  match A with
  | RTBool => RNf e
  | RTPath L e0 e1 =>
      RPath (fun r =>
        match r with
        | d0 => e0
        | d1 => e1
        | dvar j => rreflect (L (dvar j)) (papp e (dvar j))
        end)
  end.

(** [if] on a reading: a neutral scrutinee [e] gives [neu e]. *)
Definition rif (b a1 a2 : rd) (neu : tm -> rd) : rd :=
  match b with
  | RNf ttrue => a1
  | RNf tfalse => a2
  | RNf e => neu e
  | RPath _ => RNf abort
  end.

(** * Values *)

Definition stage : Type := nat -> dim.
Definition val : Type := stage -> rd.
Definition tval : Type := stage -> rty.

(** [dcomp σ τ] substitutes [τ], then [σ]. *)
Definition dcomp (sigma tau : stage) : stage := fun n => dsubst sigma (tau n).

Definition vshift (tau : stage) (v : val) : val := fun sigma => v (dcomp sigma tau).
Definition tshift (tau : stage) (T : tval) : tval := fun sigma => T (dcomp sigma tau).
Definition venv (tau : stage) (rho : nat -> val) : nat -> val :=
  fun n => vshift tau (rho n).

Definition econs (v : val) (rho : nat -> val) (n : nat) : val :=
  match n with 0 => v | S m => rho m end.

Definition vdummy : val := fun _ => RNf abort.

Definition vren (xi : nat -> nat) (v : val) : val := fun sigma => rd_ren xi (v sigma).
Definition tren (xi : nat -> nat) (T : tval) : tval := fun sigma => rty_ren xi (T sigma).

(** The term variable [0], at every stage. *)
Definition vvar0 : val := fun _ => RNf (var 0).

(** * Readback *)

(** Under a binder, the value is read at stages that extend the
    current one by the variable [0]. *)
Fixpoint readback (s : shape) (v : val) : tm :=
  match s with
  | SBool => rnf (v dvar)
  | SPath s =>
      plam (readback s (fun sigma => rapp (v (dcomp sigma dshift)) (sigma 0)))
  end.

Fixpoint readback_ty (s : shape) (T : tval) : ty :=
  match s with
  | SBool => TBool
  | SPath s =>
      TPath (readback_ty s (fun sigma => rline (T (dcomp sigma dshift)) (sigma 0)))
        (readback s (fun sigma => rend0 (T sigma)))
        (readback s (fun sigma => rend1 (T sigma)))
  end.

