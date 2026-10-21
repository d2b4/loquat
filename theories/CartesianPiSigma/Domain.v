(** The domain of normalization by evaluation for C1c: readings of
    terms at one stage, with closures for functions and neutral terms
    reflected at a type, values Kripke over substitutions of dimensions,
    renaming of the term variables of a reading, the eliminations that
    need no evaluation, and C1b's stuck composition at [bool].

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §3.2 (closures [(λt)ρ], p. 21) and §3.7 (reflected
    neutrals [↑^T e] as values, Fig. 3.6, p. 32), and C1b's Domain.v
    (CartesianPaths), whose values and path readings these restate,
    over the stages of CartesianInterval's Stages.v. Departures from C1b's domain:
    - C1c's [lam] carries no type, so a function cannot be read as a Coq
      function of its argument's reading, which would put readings
      left of an arrow in their own definition; it is read as a closure
      [RLam t ρ δ] of its body, as in Abel's untyped NbE.
    - A neutral at a type other than [bool] is read lazily as
      [RNe A ρ δ e], its type kept as a closure: applying it or
      projecting from it reflects the result at the instance of [A]'s
      family, and applying a neutral path at [0] or [1] gives the
      type's endpoint. At [bool] a neutral is read as a normal form, as
      in C1b.
    - [RBot] is the reading of a computation that ran out of fuel
      (Evaluation.v); eliminations propagate it.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.Syntax, CartesianInterval.Faces,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianInterval Require Export Stages.
From Loquat.CartesianPiSigma Require Export Syntax.
Import ListNotations.

(** * Readings *)

(** The reading of a term at one stage. A closure [RLam t ρ δ] and a
    reflected neutral [RNe A ρ δ e] interpret the term variables of [t]
    and [A] by the values [ρ], and their dimension variables by the
    dimension terms [δ] of the stage; [A] is a type other than [bool],
    and [e] a neutral term of the stage. *)
Inductive rd : Type :=
| RNf : tm -> rd
| RNe : ty -> (nat -> stage -> rd) -> stage -> tm -> rd
| RLam : tm -> (nat -> stage -> rd) -> stage -> rd
| RPair : rd -> rd -> rd
| RPath : (dim -> rd) -> rd
| RBot : rd.

(** * Values *)

Definition val : Type := stage -> rd.

Definition vshift (tau : stage) (v : val) : val := fun sigma => v (dcomp sigma tau).
Definition venv (tau : stage) (rho : nat -> val) : nat -> val :=
  fun n => vshift tau (rho n).

Definition econs (v : val) (rho : nat -> val) (n : nat) : val :=
  match n with 0 => v | S m => rho m end.

Definition vdummy : val := fun _ => RNf abort.
Definition vbot : val := fun _ => RBot.

(** * Renaming *)

(** Renaming of the term variables of a reading: of its normal forms
    and neutrals, and of the values its closures hold. *)
Fixpoint rd_ren (xi : nat -> nat) (a : rd) : rd :=
  match a with
  | RNf t => RNf (tm_ren xi t)
  | RNe A rho delta e => RNe A (fun n sigma => rd_ren xi (rho n sigma)) delta (tm_ren xi e)
  | RLam t rho delta => RLam t (fun n sigma => rd_ren xi (rho n sigma)) delta
  | RPair a b => RPair (rd_ren xi a) (rd_ren xi b)
  | RPath f => RPath (fun r => rd_ren xi (f r))
  | RBot => RBot
  end.

Definition vren (xi : nat -> nat) (v : val) : val := fun sigma => rd_ren xi (v sigma).
Definition renv (xi : nat -> nat) (rho : nat -> val) : nat -> val :=
  fun n => vren xi (rho n).

(** * Reflection and projections *)

(** A neutral [e] read at the type [A], under [ρ] and [δ]. *)
Definition rreflect (A : ty) (rho : nat -> val) (delta : stage) (e : tm) : rd :=
  match A with
  | TBool => RNf e
  | _ => RNe A rho delta e
  end.

(** A neutral read at every stage: at the stage [σ], [e]'s dimensions
    are substituted by [σ]. *)
Definition vreflect (A : ty) (rho : nat -> val) (delta : stage) (e : tm) : val :=
  fun sigma => rreflect A (venv sigma rho) (dcomp sigma delta) (tm_dsubst sigma e).

Definition vfst (a : rd) : rd :=
  match a with
  | RPair b _ => b
  | RNe (TSigma A _) rho delta e => rreflect A rho delta (fst e)
  | RBot => RBot
  | _ => RNf abort
  end.

(** The second projection of a neutral pair is reflected at the
    family's instance at its first projection [x], the value of the
    pair's first projection from the current stage on. [x] is not
    [fst e] reflected at every stage: at a stage that sends a dimension
    of a path application in [e] to an endpoint, the first projection
    is a value, not a neutral. *)
Definition vsnd (a : rd) (x : val) : rd :=
  match a with
  | RPair _ c => c
  | RNe (TSigma A B) rho delta e => rreflect B (econs x rho) delta (snd e)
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

(** * Composition at [bool] *)

(** [bool_eqb c t]: [c] and [t] are the same boolean. *)
Definition bool_eqb (c t : tm) : bool :=
  match c, t with
  | ttrue, ttrue | tfalse, tfalse => true
  | _, _ => false
  end.

(** The system of the branches [f e], one for each face [e] of [F],
    under the binder of the direction of composition. *)
Fixpoint rsys (F : list eqn) (f : eqn -> option tm) : option tm :=
  match F with
  | [] => Some abort
  | e :: F' =>
      match f e, rsys F' f with
      | Some n, Some T => Some (tsplit (cshift (eqc e)) n (cshift (disj F')) T)
      | _, _ => None
      end
  end.

(** A composition at [bool] whose direction is not trivial and whose
    cofibration [a] does not hold, as in C1b: its tube [t] is read at
    each face of [a], under the binder [z], at the face's unifier. *)
Definition rstuck (r r' : dim) (a : cof) (t : val) (b : rd) : rd :=
  let F := faces a in
  let f := fun e => rnfo (t (dup (face_mgu e))) in
  match rnfo b, rsys F f with
  | Some bn, Some T =>
      if bool_eqb bn bn
         && forallb (fun e => match f e with Some n => bool_eqb bn n | None => false end) F
      then RNf bn
      else RNf (com TBool r r' (disj F) T bn)
  | _, _ => RBot
  end.

(** The variable [0] at [bool], and the booleans, at every stage. *)
Definition vvar0 : val := fun _ => RNf (var 0).
Definition vtrue : val := fun _ => RNf ttrue.
Definition vfalse : val := fun _ => RNf tfalse.
