(** The compositions of C5's domain that are written as normal forms
    over the clauses of a canonical cofibration: the system of a stuck
    composition, and composition at [bool], the natural numbers and the
    empty type.

    Source: Written here, following C4's Domain.v (CartesianUniverses),
    with these departures for C5: natural numbers are read as normal
    forms, and the systems of a stuck composition are read over the
    clauses of the normal form of its canonical cofibration (C1a-Conj's
    [ccanon]), since C5's [NormalForms.v] reads them so, an absurd
    clause holding [abort].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export Domain.
Import ListNotations.

(** * Reading normal forms *)

(** The normal form of a reading at [bool], [nat] or the empty type,
    [None] out of fuel. *)
Definition rnfo (a : rd) : option tm :=
  match a with
  | RNf t => Some t
  | RBot => None
  | _ => Some abort
  end.

(** The system of the branches [f C], one for each clause: [abort] at an
    absurd clause, as [nfs_absurd] says. *)
Fixpoint rsys (Cs : list (list eqn)) (f : list eqn -> option tm) : option tm :=
  match Cs with
  | [] => Some abort
  | C :: Cs' =>
      match (if clause_ok C then f C else Some abort), rsys Cs' f with
      | Some n, Some T => Some (tsplit (conj C) n (dnf Cs') T)
      | _, _ => None
      end
  end.

(** [p] holds of the branch at every clause that is not absurd. *)
Definition sys_forall (Cs : list (list eqn)) (f : list eqn -> option tm) (p : tm -> bool) : bool :=
  forallb (fun C => if clause_ok C then match f C with Some n => p n | None => false end else true) Cs.

(** A composition whose direction is not trivial and whose cofibration
    does not hold, written as a normal form over the clauses of its
    canonical cofibration. *)
Definition rcom_stuck (A : ty) (r r' : dim) (a : cof) (f : list eqn -> option tm) (b : tm) :
  option tm :=
  match rsys (nf (cshift (ccanon a))) f with
  | Some T => Some (com A r r' (ccanon a) T b)
  | None => None
  end.

Definition opt_rd (o : option tm) : rd :=
  match o with Some t => RNf t | None => RBot end.

(** * Composition at [bool] *)

Definition bool_eqb (c t : tm) : bool :=
  match c, t with
  | ttrue, ttrue | tfalse, tfalse => true
  | _, _ => false
  end.

Definition rstuck (r r' : dim) (a : cof) (t : val) (b : rd) : rd :=
  let Cs := nf (cshift (ccanon a)) in
  let f := fun C => rnfo (t (face_mgu C)) in
  match rnfo b with
  | Some bn =>
      if bool_eqb bn bn && sys_forall Cs f (bool_eqb bn) then RNf bn
      else opt_rd (rcom_stuck TBool r r' a f bn)
  | None => RBot
  end.

(** * Composition at the natural numbers *)

Definition is_zero (t : tm) : bool := match t with tzero => true | _ => false end.
Definition is_succb (t : tm) : bool := match t with tsucc _ => true | _ => false end.

Definition npred (t : tm) : tm := match t with tsucc u => u | _ => abort end.

(** A composition at [nat] over normal forms: [tzero] where its base and
    branches are, a successor of the composition of the predecessors
    where they are successors ([E_com_succ]), and stuck otherwise. *)
Fixpoint rcom_nat (r r' : dim) (a : cof) (f : list eqn -> option tm) (b : tm) : option tm :=
  let Cs := nf (cshift (ccanon a)) in
  match b with
  | tzero =>
      if sys_forall Cs f is_zero then Some tzero else rcom_stuck TNat r r' a f b
  | tsucc b' =>
      if sys_forall Cs f is_succb then
        match rcom_nat r r' a (fun C => option_map npred (f C)) b' with
        | Some u => Some (tsucc u)
        | None => None
        end
      else rcom_stuck TNat r r' a f b
  | _ => rcom_stuck TNat r r' a f b
  end.

Definition rstuck_nat (r r' : dim) (a : cof) (t : val) (b : rd) : rd :=
  match rnfo b with
  | Some bn => opt_rd (rcom_nat r r' a (fun C => rnfo (t (face_mgu C))) bn)
  | None => RBot
  end.

Definition rstuck_empty (r r' : dim) (a : cof) (t : val) (b : rd) : rd :=
  match rnfo b with
  | Some bn => opt_rd (rcom_stuck TEmpty r r' a (fun C => rnfo (t (face_mgu C))) bn)
  | None => RBot
  end.
