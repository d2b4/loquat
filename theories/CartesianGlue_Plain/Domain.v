(** The domain of normalization by evaluation for C2-Plain: C2's
    readings of terms at one stage for the fragment, values Kripke over
    substitutions of dimensions, renaming, reflection and [unglue] off
    the cofibration.

    Source: Written here, following C2's Domain.v (CartesianGlue) for
    the readings that the fragment needs, after Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 7 (p. 9). C2's departures stay. Without Π, Σ
    and paths, a reading is a normal form, a neutral reflected at a
    Glue type off its cofibration, the base of an element of a Glue
    type off its cofibration, or the reading of no fuel.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue.Syntax, CartesianInterval.Faces,
    CartesianInterval.Stages, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianInterval Require Export Stages.
From Loquat.CartesianGlue Require Export Syntax.
Import ListNotations.

(** * Readings and values *)

(** The reading of a term at one stage. A reflected neutral
    [RNe A ρ δ e] interprets the term variables of the Glue type [A] by
    the values [ρ] and its dimension variables by the stage [δ]. *)
Inductive rd : Type :=
| RNf : tm -> rd
| RNe : ty -> (nat -> stage -> rd) -> stage -> tm -> rd
| RGlue : rd -> rd
| RBot : rd.

Definition val : Type := stage -> rd.

Definition vshift (tau : stage) (v : val) : val := fun sigma => v (dcomp sigma tau).

Definition venv (tau : stage) (rho : nat -> val) : nat -> val :=
  fun n => vshift tau (rho n).

Definition econs (v : val) (rho : nat -> val) (n : nat) : val :=
  match n with 0 => v | S m => rho m end.

Definition vdummy : val := fun _ => RNf abort.
Definition vbot : val := fun _ => RBot.

(** * Renaming *)

Fixpoint rd_ren (xi : nat -> nat) (a : rd) : rd :=
  match a with
  | RNf t => RNf (tm_ren xi t)
  | RNe A rho delta e => RNe A (fun n sigma => rd_ren xi (rho n sigma)) delta (tm_ren xi e)
  | RGlue b => RGlue (rd_ren xi b)
  | RBot => RBot
  end.

Definition vren (xi : nat -> nat) (v : val) : val := fun sigma => rd_ren xi (v sigma).

Definition renv (xi : nat -> nat) (rho : nat -> val) : nat -> val :=
  fun n => vren xi (rho n).

(** * Reflection *)

(** A neutral [e] read at the type [A], under [ρ] and [δ]: at a Glue
    type whose cofibration holds at [δ], at the type's [T]. *)
Fixpoint rreflect (A : ty) (rho : nat -> val) (delta : stage) (e : tm) : rd :=
  match A with
  | TGlue a T _ _ =>
      if decide [] (csubst delta a) then rreflect T rho delta e else RNe A rho delta e
  | _ => RNf e
  end.

Definition vreflect (A : ty) (rho : nat -> val) (delta : stage) (e : tm) : val :=
  fun sigma => rreflect A (venv sigma rho) (dcomp sigma delta) (tm_dsubst sigma e).

(** A cofibration written by its faces, as C2 writes it. *)
Definition ccanon (a : cof) : cof := disj (faces a).

(** [unglue] off the cofibration: the base of an element, or the
    neutral [unglue] at the base, its equivalence replaced by
    [abort]. *)
Definition vunglue (a : rd) : rd :=
  match a with
  | RGlue b => b
  | RNe (TGlue c _ _ B) rho delta e =>
      rreflect B rho delta (unglue (ccanon (csubst delta c)) abort e)
  | RBot => RBot
  | _ => RNf abort
  end.

(** The normal form at [bool] of a reading, [None] out of fuel. *)
Definition rnfo (a : rd) : option tm :=
  match a with
  | RNf t => Some t
  | RBot => None
  | _ => Some abort
  end.

Definition vvar0 : val := fun _ => RNf (var 0).
Definition vtrue : val := fun _ => RNf ttrue.
Definition vfalse : val := fun _ => RNf tfalse.
