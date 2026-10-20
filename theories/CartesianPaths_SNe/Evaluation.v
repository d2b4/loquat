(** Normalization by evaluation for C1b-SNe: a domain of values that
    are Kripke over substitutions of dimensions, evaluation of terms
    and types into it, reflection of neutral terms, reification of
    values as normal forms, and the normalization function.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §5
    (untyped domain, evaluation and readback, pp. 18–23), whose values
    carry a stage of their modal context as these carry a substitution
    of dimensions; and, for the boundaries of a neutral path,
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Fig. 6 (p. 9), where a neutral of a path
    type applied to [0] or [1] is its endpoint. Departures:
    - A value is a function from a substitution of dimensions, the
      stage, to its reading there: a normal form at [bool], and at a
      path type a Coq function from the dimension terms of the stage.
      A neutral is read again at each stage, so that it reaches its
      endpoint at the stages where its dimension becomes [0] or [1]:
      this is how the domain carries stabilized neutrals.
    - Readings hold Coq functions, so they are compared by [req], an
      equality that reads functions pointwise, and no function
      extensionality is assumed.
    - Term variables are never bound by C1b-SNe's rules, so the
      environment of a judgment is the one of its context
      ([env]), whose variables are reflected at their types.
    - Values outside the fragment, and ill-typed applications, read as
      [abort], which no normal form contains.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.NormalForms, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export NormalForms.
Import ListNotations.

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

(** * Values *)

Definition stage : Type := nat -> dim.
Definition val : Type := stage -> rd.
Definition sty : Type := stage -> rty.

(** [dcomp σ τ] substitutes [τ], then [σ]. *)
Definition dcomp (sigma tau : stage) : stage := fun n => dsubst sigma (tau n).

Definition vshift (tau : stage) (v : val) : val := fun sigma => v (dcomp sigma tau).
Definition tshift (tau : stage) (T : sty) : sty := fun sigma => T (dcomp sigma tau).
Definition venv (tau : stage) (rho : nat -> val) : nat -> val :=
  fun n => vshift tau (rho n).

Definition vcons (v : val) (rho : nat -> val) (n : nat) : val :=
  match n with 0 => v | S m => rho m end.

Definition vdummy : val := fun _ => RNf abort.

(** * Reification *)

(** Under a binder, the value is read at stages that extend the
    current one by the variable [0]. *)
Fixpoint reify (s : shape) (v : val) : tm :=
  match s with
  | SBool => rnf (v dvar)
  | SPath s =>
      plam (reify s (fun sigma => rapp (v (dcomp sigma dshift)) (sigma 0)))
  end.

Fixpoint reifyty (s : shape) (T : sty) : ty :=
  match s with
  | SBool => TBool
  | SPath s =>
      TPath (reifyty s (fun sigma => rline (T (dcomp sigma dshift)) (sigma 0)))
        (reify s (fun sigma => rend0 (T sigma)))
        (reify s (fun sigma => rend1 (T sigma)))
  end.

(** * Evaluation *)

(** [if] on a reading: a neutral scrutinee [e] gives [neu e]. *)
Definition rif (b a1 a2 : rd) (neu : tm -> rd) : rd :=
  match b with
  | RNf ttrue => a1
  | RNf tfalse => a2
  | RNf e => neu e
  | RPath _ => RNf abort
  end.

(** [eval t ρ δ]: [t]'s term variables valued by [ρ], its dimension
    variables by the terms [δ] of the current stage. The motive of an
    [if] binds a term variable that it does not use. *)
Fixpoint eval (t : tm) (rho : nat -> val) (delta : stage) : val :=
  match t with
  | var n => rho n
  | ttrue => fun _ => RNf ttrue
  | tfalse => fun _ => RNf tfalse
  | tif C u v1 v2 =>
      let T := evalty C (vcons vdummy rho) delta in
      let b := eval u rho delta in
      let w1 := eval v1 rho delta in
      let w2 := eval v2 rho delta in
      fun sigma =>
        rif (b sigma) (w1 sigma) (w2 sigma) (fun e =>
          rreflect (T sigma)
            (tif (ty_ren S (reifyty (shape_of C) (tshift sigma T))) e
               (reify (shape_of C) (vshift sigma w1))
               (reify (shape_of C) (vshift sigma w2))))
  | plam t =>
      fun sigma =>
        RPath (fun r => eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
  | papp t r =>
      fun sigma => rapp (eval t rho delta sigma) (dsubst sigma (dsubst delta r))
  | _ => fun _ => RNf abort
  end

with evalty (A : ty) (rho : nat -> val) (delta : stage) : sty :=
  match A with
  | TBool => fun _ => RTBool
  | TPath A a0 a1 =>
      fun sigma =>
        RTPath
          (fun r => evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
          (eval a0 rho delta sigma) (eval a1 rho delta sigma)
  end.

(** The environment of a context, whose variable [n] is the neutral
    [var (ξ n)] reflected at its type. *)
Fixpoint env (Gamma : list ty) (xi : nat -> nat) : nat -> val :=
  match Gamma with
  | [] => fun n _ => RNf (var (xi n))
  | A :: Gamma =>
      vcons
        (fun sigma =>
           rreflect (evalty A (env Gamma (fun n => xi (S n))) dvar sigma) (var (xi 0)))
        (env Gamma (fun n => xi (S n)))
  end.

(** * The normalization function *)

Definition norm (Gamma : list ty) (A : ty) (t : tm) : tm :=
  reify (shape_of A) (eval t (env Gamma (fun n => n)) dvar).

Definition normty (Gamma : list ty) (A : ty) : ty :=
  reifyty (shape_of A) (evalty A (env Gamma (fun n => n)) dvar).

(** * Examples *)

(** [p] is [true] at [0] and [false] at [1]. *)
Example norm_papp0 : norm ctx_p TBool (papp (var 0) d0) = ttrue.
Proof. reflexivity. Qed.

Example norm_papp1 : norm ctx_p TBool (papp (var 0) d1) = tfalse.
Proof. reflexivity. Qed.

(** A variable of a path type is η-expanded. *)
Example norm_eta :
  norm ctx_p (TPath TBool ttrue tfalse) (var 0) = plam (papp (var 0) (dvar 0)).
Proof. reflexivity. Qed.

(** The redex [(Λx. p x) 0] goes through β and then the boundary. *)
Example norm_beta :
  norm ctx_p TBool (papp (plam (papp (var 0) (dvar 0))) d0) = ttrue.
Proof. reflexivity. Qed.

(** [if p x then true else false] is stuck, and its normal form is
    itself. *)
Example norm_if :
  norm ctx_p TBool (tif (ty_ren S TBool) (papp (var 0) (dvar 0)) ttrue tfalse)
  = tif (ty_ren S TBool) (papp (var 0) (dvar 0)) ttrue tfalse.
Proof. reflexivity. Qed.

(** A path type's endpoints are normalized. *)
Example normty_path :
  normty ctx_p (TPath TBool (papp (var 0) d0) (tif TBool ttrue tfalse ttrue))
  = TPath TBool ttrue tfalse.
Proof. reflexivity. Qed.
