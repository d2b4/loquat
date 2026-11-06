(** The domain of normalization by evaluation for C4: C3's readings of
    terms at one stage, values Kripke over substitutions of dimensions,
    renaming, the stuck composition at [bool] and the circle's
    readings, with the readings of codes: a code is read as the closure
    of the type it decodes to, a neutral code as a normal form, and the
    lift of a code as the code with its parts lifted, or the lift of
    the neutral.

    Source: Written here, following C3's Domain.v (CartesianCircle),
    and through it C2's and C1c's, and, for codes, C4-SNe's Domain.v
    (CartesianUniverses_SNe), whose reading of a code is the reading
    of the type it decodes to, as in McTT's domain, which C4's Norm
    follows by the decision of 2026-10-22 on its part (n3b). C3's
    departures stay. Departures for the universes:
    - C3's types are read as syntax under a closure, so a code [RCode A
      ρ δ] is read as the closure of its decoding [A]: [TEl (cpi a b)]
      is [TPi (TEl a) (TEl b)] by [TE_El_pi], and so on for each code.
      A decoding is never a [TEl] at its head, so reading [TEl a]
      through a code's closure reaches a type former in one step.
    - Reflection at [TEl a] reads [a] first, which needs evaluation, so
      reflection and the projections that reflect, Domain.v's in C3,
      move to Evaluation.v's block, by fuel.
    - The lift of a code is the code with the codes of its parts
      lifted in its decoding ([ty_lift]), as [E_lift_pi] to
      [E_lift_glue] push a lift into a code's parts, so that a neutral
      part reads back lifted to the universe's level; the level is read
      off the universe at readback. The lift of a neutral code is the
      neutral [clift e], which [unlift] strips for its decoding, since
      [TEl (clift e)] equals [TEl e], and which readback at a universe
      pushes into code formers ([pushlift]). Any other reading, which
      no code has, the lift keeps.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Syntax, CartesianInterval.FacesCanon,
    CartesianInterval.Stages, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import FacesCanon Decision.
From Loquat.CartesianInterval Require Export Stages.
From Loquat.CartesianUniverses Require Export Syntax.
Import ListNotations.

(** * Readings *)

(** The reading of a term at one stage. A closure [RLam t ρ δ] and a
    reflected neutral [RNe A ρ δ e] interpret the term variables of [t]
    and [A] by the values [ρ], and their dimension variables by the
    dimension terms [δ] of the stage; [A] is a type other than [bool]
    and the circle, and [e] a neutral term of the stage. A code
    [RCode A ρ δ] is read as the closure of its decoding [A]. A stuck
    composition in the circle [RHcom r r' a t u] holds its tube [t], a
    value at the stages that extend the current one by the variable
    [0] of its direction, and its base [u]. *)
Inductive rd : Type :=
| RNf : tm -> rd
| RNe : ty -> (nat -> stage -> rd) -> stage -> tm -> rd
| RLam : tm -> (nat -> stage -> rd) -> stage -> rd
| RPair : rd -> rd -> rd
| RPath : (dim -> rd) -> rd
| RGlue : rd -> rd
| RHcom : dim -> dim -> cof -> (stage -> rd) -> (stage -> rd) -> rd
| RCode : ty -> (nat -> stage -> rd) -> stage -> rd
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
  | RHcom r r' a t u =>
      RHcom r r' a (fun sigma => rd_ren xi (t sigma)) (fun sigma => rd_ren xi (u sigma))
  | RCode A rho delta => RCode A (fun n sigma => rd_ren xi (rho n sigma)) delta
  | RBot => RBot
  end.

Definition vren (xi : nat -> nat) (v : val) : val := fun sigma => rd_ren xi (v sigma).
Definition renv (xi : nat -> nat) (rho : nat -> val) : nat -> val :=
  fun n => vren xi (rho n).

(** * Cofibrations and normal forms at [bool] *)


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

(** The variable [0] at [bool] or the circle, and the booleans, at
    every stage. *)
Definition vvar0 : val := fun _ => RNf (var 0).
Definition vtrue : val := fun _ => RNf ttrue.
Definition vfalse : val := fun _ => RNf tfalse.

(** * The circle *)

(** [loop] at a dimension term: [base] at an endpoint, as [E_loop_end]
    says. *)
Definition rloop (r : dim) : rd :=
  match r with
  | dvar j => RNf (tloop (dvar j))
  | _ => RNf tbase
  end.

Definition vbase : val := fun _ => RNf tbase.

(** [loop] at the variable [0] of each stage, the bound variable of a
    loop. *)
Definition vloop0 : val := fun sigma => rloop (sigma 0).

(** A tube, a value at the stages that extend one by a variable [0], as
    a path: at the stage [σ], the tube at [σ] extended by [s]. *)
Definition vtube (t : val) : val := fun sigma => RPath (fun s => t (dscons s sigma)).

(** * Codes *)

(** The lift of a decoding: each code it decodes its parts by is
    lifted, as the equations [E_lift_pi] to [E_lift_glue] lift a code's
    parts. *)
Fixpoint ty_lift (A : ty) : ty :=
  match A with
  | TPi A B => TPi (ty_lift A) (ty_lift B)
  | TSigma A B => TSigma (ty_lift A) (ty_lift B)
  | TPath A a0 a1 => TPath (ty_lift A) a0 a1
  | TGlue a T f B => TGlue a (ty_lift T) f (ty_lift B)
  | TEl a => TEl (clift a)
  | A => A
  end.

Lemma ty_ren_lift xi A : ty_ren xi (ty_lift A) = ty_lift (ty_ren xi A).
Proof.
  revert xi; induction A; intros xi; simpl; try reflexivity;
    rewrite ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.

Lemma ty_dsubst_lift sigma A : ty_dsubst sigma (ty_lift A) = ty_lift (ty_dsubst sigma A).
Proof.
  revert sigma; induction A; intros sigma; simpl; try reflexivity;
    rewrite ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.

(** The lift of a code's reading: a code is read as its decoding, whose
    parts the lift lifts; a neutral code [e] gives the neutral
    [clift e]; any other reading, which no code has, is kept. *)
Definition rlift (a : rd) : rd :=
  match a with
  | RCode A rho delta => RCode (ty_lift A) rho delta
  | RNf e => RNf (clift e)
  | a => a
  end.

(** The code whose decoding is [A], under [ρ] and [δ], at every
    stage. *)
Definition vcode (A : ty) (rho : nat -> val) (delta : stage) : val :=
  fun sigma => RCode A (venv sigma rho) (dcomp sigma delta).

(** A neutral code without its lifts, the code its decoding is read
    by. *)
Fixpoint unlift (e : tm) : tm :=
  match e with
  | clift e => unlift e
  | _ => e
  end.

(** The lift of a normal code: pushed into the parts of a code former,
    as the reductions [R_lift_pi] to [R_lift_glue] push it, kept off
    [abort], and [clift] of any other term. *)
Fixpoint nflift (t : tm) : tm :=
  match t with
  | cU l j => cU (S l) j
  | cbool l => cbool (S l)
  | cs1 l => cs1 (S l)
  | cpi a b => cpi (nflift a) (nflift b)
  | csigma a b => csigma (nflift a) (nflift b)
  | cpath a a0 a1 => cpath (nflift a) a0 a1
  | cglue c t f b => cglue c (nflift t) f (nflift b)
  | tsplit a t b u => tsplit a (nflift t) b (nflift u)
  | abort => abort
  | t => clift t
  end.

(** A neutral code with its lifts pushed into its code formers, as a
    universe reads it back, so that the readback of a lift is the
    [nflift] of the readback of the code. *)
Fixpoint pushlift (e : tm) : tm :=
  match e with
  | clift e => nflift (pushlift e)
  | _ => e
  end.
