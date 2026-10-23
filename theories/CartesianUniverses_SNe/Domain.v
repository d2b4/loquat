(** The domain of normalization by evaluation for C4-SNe: readings of
    terms and types at one stage, in which a code is read as the type
    it decodes to; values Kripke over substitutions of dimensions;
    reflection of neutral terms, [if] on a reading, and readback of
    values as normal forms, by fuel.

    Source: Written here, following CartesianPaths.Domain (C1b and
    C1b-SNe), which follows Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §5, and
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Fig. 6. Departures from C1b's domain:
    - A reading of a term may be a code, [RCode A], read as the reading
      [A] of the type it decodes to, and a type may be the universe or
      the decoding [RTNe e] of a neutral code [e]; [decode] reads a
      term reading as a type, so that [TEl a] is read as the decoding
      of [a]'s reading.
    - C1b reads back by recursion on the shape of the syntactic type.
      Here the shape of [TEl a] is that of [a]'s reading, which varies
      with the stage: a neutral line of codes decodes at [0] and [1] to
      its endpoints. So readback recurs on fuel, and [rdepth] and
      [vdepth] give a fuel from a reading.
    - No renaming of readings: no rule of C4-SNe reads a value under a
      binder of a term variable, as in C1b-SNe.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianInterval.Stages,
    CartesianUniverses_SNe.Examples, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Stages.
From Loquat.CartesianUniverses_SNe Require Export Examples.
Import ListNotations.

(** * Readings *)

(** The reading of a term and of a type at one stage. A path is read as
    a function of the dimension terms of the stage, a code as the type
    it decodes to, and a type of a path type as its line and the
    readings of its endpoints. *)
Inductive rd : Type :=
| RNf : tm -> rd
| RPath : (dim -> rd) -> rd
| RCode : rty -> rd
with rty : Type :=
| RTBool : rty
| RTPath : (dim -> rty) -> rd -> rd -> rty
| RTU : rty
| RTNe : tm -> rty.

Fixpoint req (a b : rd) : Prop :=
  match a, b with
  | RNf t, RNf t' => t = t'
  | RPath f, RPath g => forall r, req (f r) (g r)
  | RCode A, RCode B => rteq A B
  | _, _ => False
  end
with rteq (A B : rty) : Prop :=
  match A, B with
  | RTBool, RTBool => True
  | RTPath L e0 e1, RTPath L' e0' e1' =>
      (forall r, rteq (L r) (L' r)) /\ req e0 e0' /\ req e1 e1'
  | RTU, RTU => True
  | RTNe e, RTNe e' => e = e'
  | _, _ => False
  end.

(** A term reading as a type: a code is the type it decodes to, and a
    neutral code a neutral type. *)
Definition decode (a : rd) : rty :=
  match a with
  | RCode A => A
  | RNf e => RTNe e
  | RPath _ => RTNe abort
  end.

Definition rapp (a : rd) (r : dim) : rd :=
  match a with
  | RPath f => f r
  | RNf t => RNf (papp t r)
  | RCode _ => RNf abort
  end.

Definition rline (A : rty) (r : dim) : rty :=
  match A with RTPath L _ _ => L r | _ => RTNe abort end.

Definition rend0 (A : rty) : rd :=
  match A with RTPath _ e0 _ => e0 | _ => RNf abort end.

Definition rend1 (A : rty) : rd :=
  match A with RTPath _ _ e1 => e1 | _ => RNf abort end.

Definition rnf (a : rd) : tm := match a with RNf t => t | _ => abort end.

(** A neutral [e] read at a type: at a path type, its application to
    [0] or [1] is the endpoint, and to a variable a neutral again; at
    the universe, it is a neutral code. *)
Fixpoint rreflect (A : rty) (e : tm) : rd :=
  match A with
  | RTPath L e0 e1 =>
      RPath (fun r =>
        match r with
        | d0 => e0
        | d1 => e1
        | dvar j => rreflect (L (dvar j)) (papp e (dvar j))
        end)
  | _ => RNf e
  end.

(** [if] on a reading: a neutral scrutinee [e] gives [neu e]. *)
Definition rif (b a1 a2 : rd) (neu : tm -> rd) : rd :=
  match b with
  | RNf ttrue => a1
  | RNf tfalse => a2
  | RNf e => neu e
  | _ => RNf abort
  end.

(** The fuel that reads back a reading: the nesting of its paths and
    codes, with the lines of path types read at a variable and at both
    endpoints, and one step at the universe, whose readback reads its
    value back as a code. *)
Fixpoint vdepth (a : rd) : nat :=
  match a with
  | RNf _ => 0
  | RPath f => S (vdepth (f (dvar 0)))
  | RCode A => S (rdepth A)
  end
with rdepth (A : rty) : nat :=
  match A with
  | RTPath L e0 e1 =>
      S (rdepth (L (dvar 0)) + rdepth (L d0) + rdepth (L d1) + vdepth e0 +
         vdepth e1)
  | RTU => 1
  | _ => 0
  end.

(** * Values *)

Definition val : Type := stage -> rd.
Definition tval : Type := stage -> rty.

Definition vshift (tau : stage) (v : val) : val := fun sigma => v (dcomp sigma tau).
Definition tshift (tau : stage) (T : tval) : tval := fun sigma => T (dcomp sigma tau).
Definition venv (tau : stage) (rho : nat -> val) : nat -> val :=
  fun n => vshift tau (rho n).

Definition econs (v : val) (rho : nat -> val) (n : nat) : val :=
  match n with 0 => v | S m => rho m end.

Definition vdummy : val := fun _ => RNf abort.

(** Under a binder of a dimension: the value read at stages that extend
    the current one by the variable [0]. *)
Definition vline (v : val) : val := fun sigma => rapp (v (dcomp sigma dshift)) (sigma 0).
Definition tline (T : tval) : tval := fun sigma => rline (T (dcomp sigma dshift)) (sigma 0).

(** The type at an endpoint of a path type, and its endpoints. *)
Definition tend (r : dim) (T : tval) : tval := fun sigma => rline (T sigma) r.
Definition vend0 (T : tval) : val := fun sigma => rend0 (T sigma).
Definition vend1 (T : tval) : val := fun sigma => rend1 (T sigma).

Definition vdecode (v : val) : tval := fun sigma => decode (v sigma).

(** * Readback *)

(** [readback n T v] reads back the value [v] of type [T] with fuel
    [n], by the reading of [T] at the current stage; [readback_code]
    reads back a type as its code. *)
Fixpoint readback (n : nat) (T : tval) (v : val) {struct n} : tm :=
  match n with
  | 0 => abort
  | S n =>
      match T dvar with
      | RTPath _ _ _ => plam (readback n (tline T) (vline v))
      | RTU => readback_code n (vdecode v)
      | _ => rnf (v dvar)
      end
  end
with readback_code (n : nat) (T : tval) {struct n} : tm :=
  match n with
  | 0 => abort
  | S n =>
      match T dvar with
      | RTBool => cbool 0
      | RTPath _ _ _ =>
          cpath (readback_code n (tline T)) (readback n (tend d0 T) (vend0 T))
            (readback n (tend d1 T) (vend1 T))
      | RTU => abort
      | RTNe e => e
      end
  end.

Fixpoint readback_ty (n : nat) (T : tval) : ty :=
  match n with
  | 0 => TBool
  | S n =>
      match T dvar with
      | RTBool => TBool
      | RTPath _ _ _ =>
          TPath (readback_ty n (tline T)) (readback n (tend d0 T) (vend0 T))
            (readback n (tend d1 T) (vend1 T))
      | RTU => TU 0
      | RTNe e => TEl e
      end
  end.

(** The fuel of a value and of a type, from their readings at the
    current stage. *)
Definition fuel (T : tval) (v : val) : nat := S (rdepth (T dvar) + vdepth (v dvar)).
Definition tfuel (T : tval) : nat := S (rdepth (T dvar)).

(** The neutral case of [if] at stage [σ], of motive [T] and branches
    [w1] and [w2]: the neutral scrutinee [e] in the [if] of the motive
    and branches read back, with the fuel of their readings. *)
Definition ifneu (T : tval) (w1 w2 : val) (sigma : stage) (e : tm) : rd :=
  let k := S (rdepth (T sigma) + vdepth (w1 sigma) + vdepth (w2 sigma)) in
  rreflect (T sigma)
    (tif (ty_ren S (readback_ty k (tshift sigma T))) e
       (readback k (tshift sigma T) (vshift sigma w1))
       (readback k (tshift sigma T) (vshift sigma w2))).
