(** The domain of normalization by evaluation for C2: C1c's readings
    of terms at one stage, values Kripke over substitutions of
    dimensions, renaming, the eliminations that need no evaluation and
    C1b's stuck composition at [bool], with the readings of Glue types:
    an element of a Glue type off its cofibration, reflection at a Glue
    type, and [unglue] off the cofibration.

    Source: Written here, following C1c's Domain.v (CartesianPiSigma),
    after Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §3.2 (p. 21) and
    §3.7 (Fig. 3.6, p. 32), and, for Glue types, Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 7 (p. 9): their neutral [unglue] carries no
    equivalence, and their normal forms of a Glue type and of [englue]
    hold the parts that live under the cofibration as partial normal
    forms, defined on it. C1c's departures stay. Departures for Glue:
    - A value is Kripke over stages, so at each stage the value of
      [glue a t b] is [t]'s where [a] holds; off [a] it is read as
      [RGlue], which keeps only the reading of the base [b]. The part
      [t], typed only under [a], is not read off [a]: it is recovered
      at the stages where [a] holds, as Sterling and Angiuli's partial
      normal forms are (the decision of 2026-10-22 in the backlog,
      option (a)).
    - Reflection at a Glue type reads at its [T] where its cofibration
      holds, and is lazy, as at other types, off it. [unglue] of such a
      neutral off the cofibration is the neutral [unglue a abort e] at
      the base: as in Sterling and Angiuli, the neutral form holds no
      equivalence, and [abort] stands for it. Its [a] is written by its
      faces, the canonical form of CartesianInterval's Faces.v, as C1c's
      stuck composition writes its cofibration, so that cofibrations
      that entail each other give one neutral (the decision of
      2026-10-22 in the backlog on canonical cofibrations). Where the cofibration
      holds, [unglue] applies the equivalence, which needs evaluation
      (Evaluation.v).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.Syntax, CartesianInterval.Faces,
    CartesianInterval.Stages, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianInterval Require Export Stages.
From Loquat.CartesianGlue Require Export Syntax.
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
| RGlue : rd -> rd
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
  | RGlue b => RGlue (rd_ren xi b)
  | RBot => RBot
  end.

Definition vren (xi : nat -> nat) (v : val) : val := fun sigma => rd_ren xi (v sigma).
Definition renv (xi : nat -> nat) (rho : nat -> val) : nat -> val :=
  fun n => vren xi (rho n).

(** * Reflection and projections *)

(** A neutral [e] read at the type [A], under [ρ] and [δ]. At a Glue
    type whose cofibration holds at [δ], it is read at the type's [T]. *)
Fixpoint rreflect (A : ty) (rho : nat -> val) (delta : stage) (e : tm) : rd :=
  match A with
  | TBool => RNf e
  | TGlue a T _ _ =>
      if decide [] (csubst delta a) then rreflect T rho delta e else RNe A rho delta e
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

(** A cofibration written by its faces, the canonical form of
    Faces.v: cofibrations that entail each other are written alike
    ([faces_equiv]), as [rstuck] below writes a stuck composition's. *)
Definition ccanon (a : cof) : cof := disj (faces a).

(** [unglue] off the cofibration of the Glue type: the base of an
    element, or the neutral [unglue] at the base, its equivalence
    replaced by [abort] and its cofibration written by its faces. *)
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
