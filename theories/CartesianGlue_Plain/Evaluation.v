(** Normalization by evaluation for C2-Plain: C2's evaluation of the
    fragment's terms into the readings of Domain.v and readback of
    values, by recursion on a fuel, with readback of a Glue type that
    keeps its parts, the variant (a′) of the experiment "Lifting
    plainness from C2's Dec".

    Source: Written here, following C2's Evaluation.v (CartesianGlue)
    for the fragment, after Sterling and Angiuli, Normalization for
    Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 7 (p. 9),
    whose normal Glue type holds its [T] as a partial normal type and
    its equivalence as a partial normal form, defined on the
    cofibration. C2's departures stay but one:
    - Readback of a Glue type off its cofibration keeps its parts. C2
      writes [TGlue a TBool abort B'], placeholders for [T] and the
      equivalence. Here [T] is read at each face of the cofibration,
      and the instances are written as a chain of Glue types, one for
      each face, over [bool] ([rbsys_ty]): C2's syntax has no systems
      of types, and this chain stands for one, as the term system
      [rbsys] stands for the part of a [glue]. Both open terms of the
      equivalence are read the same way, at each face under the binder
      of their argument, as systems of terms.
    - [unglue a (qeqv f g) h] where [a] holds evaluates [f] with [h]
      for its variable, the fragment's [E_unglue_face].

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Domain, CartesianGlue_Plain.Typing,
    CartesianInterval.FacesCanon, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import FacesCanon Decision.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export Domain.
Import ListNotations.

(** * Systems at faces *)

(** The system of the terms [rb e] at the faces [es], as C2's. *)
Fixpoint rbsys (rb : eqn -> option tm) (es : list eqn) : option tm :=
  match es with
  | [] => Some abort
  | e :: es =>
      match rb e, rbsys rb es with
      | Some t, Some s => Some (tsplit (eqc e) t (disj es) s)
      | _, _ => None
      end
  end.

(** The system of the types [rb e] at the faces [es]: a Glue type of
    [rb e] on each face, over the rest, and [bool] for none. *)
Fixpoint rbsys_ty (rb : eqn -> option ty) (es : list eqn) : option ty :=
  match es with
  | [] => Some TBool
  | e :: es =>
      match rb e, rbsys_ty rb es with
      | Some T, Some S' => Some (TGlue (eqc e) T abort S')
      | _, _ => None
      end
  end.

(** * Evaluation *)

Fixpoint eval (n : nat) (t : tm) (rho : nat -> val) (delta : stage) {struct n} : val :=
  match n with
  | 0 => vbot
  | S n =>
      match t with
      | var k => rho k
      | ttrue => vtrue
      | tfalse => vfalse
      | tif C u v1 v2 =>
          let b := eval n u rho delta in
          let w1 := eval n v1 rho delta in
          let w2 := eval n v2 rho delta in
          fun sigma =>
            vif n C (venv sigma rho) (dcomp sigma delta) (vshift sigma b)
              (vshift sigma w1) (vshift sigma w2)
      | tsplit a t b u =>
          let w1 := eval n t rho delta in
          let w2 := eval n u rho delta in
          fun sigma =>
            if decide [] (csubst (dcomp sigma delta) a) then w1 sigma else w2 sigma
      | glue a t b =>
          let w := eval n t rho delta in
          let wb := eval n b rho delta in
          fun sigma =>
            if decide [] (csubst (dcomp sigma delta) a) then w sigma else RGlue (wb sigma)
      | unglue a e h => vunglue_at n a e rho delta (eval n h rho delta)
      | _ => vdummy
      end
  end

(** [unglue] along [a], with the equivalence [e], of the value [h]:
    where [a] holds, [e]'s function at [h]; elsewhere Domain.v's
    [vunglue]. *)
with vunglue_at (n : nat) (a : cof) (e : tm) (rho : nat -> val) (delta : stage) (h : val)
  {struct n} : val :=
  match n with
  | 0 => vbot
  | S n =>
      fun sigma =>
        if decide [] (csubst (dcomp sigma delta) a)
        then match e with
             | pair (lam f) _ =>
                 eval n f (econs (vshift sigma h) (venv sigma rho)) (dcomp sigma delta) dvar
             | _ => RNf abort
             end
        else vunglue (h sigma)
  end

(** [if] with motive [C] under [ρ] and [δ]: a neutral scrutinee gives a
    neutral, whose motive and branches are read back. *)
with vif (n : nat) (C : ty) (rho : nat -> val) (delta : stage) (b w1 w2 : val)
  {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match b dvar with
      | RNf ttrue => w1 dvar
      | RNf tfalse => w2 dvar
      | RNf e =>
          match readback_ty n C (econs vvar0 (renv S rho)) delta,
                readback n C (econs vtrue rho) delta w1,
                readback n C (econs vfalse rho) delta w2 with
          | Some C', Some v1, Some v2 => rreflect C (econs b rho) delta (tif C' e v1 v2)
          | _, _, _ => RBot
          end
      | RBot => RBot
      | _ => RNf abort
      end
  end

(** * Readback *)

with readback (n : nat) (A : ty) (rho : nat -> val) (delta : stage) (v : val)
  {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
      match A with
      | TBool => rnfo (v dvar)
      | TGlue a T e B =>
          if decide [] (csubst delta a) then readback n T rho delta v
          else
            match rbsys (fun f => readback n T (venv (face_mgu f) rho) (dcomp (face_mgu f) delta)
                                  (vshift (face_mgu f) v))
                    (faces (csubst delta a)),
                  readback n B rho delta (vunglue_at n a e rho delta v) with
            | Some s, Some u => Some (glue (ccanon (csubst delta a)) s u)
            | _, _ => None
            end
      | _ => None
      end
  end

(** An open term [f] of the equivalence, at the face [e'], read under
    the binder of its argument, of type [A], into [B]. *)
with readback_open (n : nat) (A B : ty) (f : tm) (rho : nat -> val) (delta : stage)
  {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
      let x := vreflect A (renv S rho) delta (var 0) in
      readback n (ty_ren S B) (econs x (renv S rho)) delta (eval n f (econs x (renv S rho)) delta)
  end

with readback_ty (n : nat) (A : ty) (rho : nat -> val) (delta : stage) {struct n}
  : option ty :=
  match n with
  | 0 => None
  | S n =>
      match A with
      | TBool => Some TBool
      | TGlue a T e B =>
          if decide [] (csubst delta a) then readback_ty n T rho delta
          else
            let F := faces (csubst delta a) in
            match e with
            | pair (lam f) (lam g) =>
                match rbsys_ty (fun p => readback_ty n T (venv (face_mgu p) rho)
                                          (dcomp (face_mgu p) delta)) F,
                      rbsys (fun p => readback_open n T B f (venv (face_mgu p) rho)
                                       (dcomp (face_mgu p) delta)) F,
                      rbsys (fun p => readback_open n B T g (venv (face_mgu p) rho)
                                       (dcomp (face_mgu p) delta)) F,
                      readback_ty n B rho delta with
                | Some T', Some f', Some g', Some B' =>
                    Some (TGlue (ccanon (csubst delta a)) T' (qeqv f' g') B')
                | _, _, _, _ => None
                end
            | _ => None
            end
      | _ => None
      end
  end.

(** The environment of a context, whose variable [k] is the neutral
    [var (ξ k)] reflected at its type. *)
Fixpoint env (Gamma : list ty) (xi : nat -> nat) : nat -> val :=
  match Gamma with
  | [] => fun k _ => RNf (var (xi k))
  | A :: Gamma =>
      let rho := env Gamma (fun k => xi (S k)) in
      econs (vreflect A rho dvar (var (xi 0))) rho
  end.

(** * The normalization function *)

(** [None] when the fuel [n] does not suffice. *)
Definition norm (n : nat) (Gamma : list ty) (A : ty) (t : tm) : option tm :=
  let rho := env Gamma (fun k => k) in
  readback n A rho dvar (eval n t rho dvar).

Definition normty (n : nat) (Gamma : list ty) (A : ty) : option ty :=
  readback_ty n A (env Gamma (fun k => k)) dvar.
