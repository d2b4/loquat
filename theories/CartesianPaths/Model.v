(** A model of C1b over the two-point interval: values, the evaluation
    of terms under a valuation of the dimension variables in [{0, 1}],
    and types read as predicates on values.

    Source: Written here, from the rules of [Typing.v] (Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §§2.4–2.13) and the
    valuations of C1a's [Valuations.v].

    A valuation [ρ] sends each dimension variable to [false] (0) or
    [true] (1), and a cofibration holds at [ρ] when C1a's [sat] holds at
    the substitution of [d0] and [d1] that [ρ] gives. A path is the
    pair of its endpoints: over two points a path is determined by them,
    so path types are singletons, and [com] is the tube at [r'] when its
    cofibration holds and, otherwise, the base in [bool] and the
    endpoints at [r'] in a path type. The model ignores the interior of
    the interval, so it shows consistency but not that [bool] has no
    path from [true] to [false].

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.Typing, CartesianInterval.Valuations,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Export Valuations.
From Loquat.CartesianPaths Require Export Typing.
Import ListNotations.

(** * Values and evaluation *)

Inductive value : Type :=
| vtrue : value
| vfalse : value
| vpath : value -> value -> value
| vjunk : value.

Definition vapp (v : value) (z : bool) : value :=
  match v with
  | vpath x y => if z then y else x
  | _ => vjunk
  end.

Definition vcons (v : value) (g : nat -> value) (n : nat) : value :=
  match n with
  | 0 => v
  | S m => g m
  end.

(** [ev t ρ g]: the value of [t] at the valuation [ρ] of dimension
    variables and the values [g] of term variables. *)
Fixpoint ev (t : tm) (rho : nat -> bool) (g : nat -> value) : value :=
  match t with
  | var n => g n
  | ttrue => vtrue
  | tfalse => vfalse
  | tif _ u v1 v2 =>
      match ev u rho g with
      | vtrue => ev v1 rho g
      | vfalse => ev v2 rho g
      | _ => vjunk
      end
  | plam t => vpath (ev t (bcons false rho) g) (ev t (bcons true rho) g)
  | papp t r => vapp (ev t rho g) (deval rho r)
  | com A r r' a t b =>
      if satb (dval rho) a then ev t (bcons (deval rho r') rho) g
      else match A with
           | TBool => ev b rho g
           | TPath _ a0 a1 =>
               vpath (ev a0 (bcons (deval rho r') rho) g)
                 (ev a1 (bcons (deval rho r') rho) g)
           end
  | abort => vjunk
  | tsplit a t b u => if satb (dval rho) a then ev t rho g else ev u rho g
  end.

(** [com] when its cofibration fails: the base in [bool], the endpoints
    in a path type. *)
Definition coev (A : ty) (rho : nat -> bool) (g : nat -> value) (x : value) :
  value :=
  match A with
  | TBool => x
  | TPath _ a0 a1 => vpath (ev a0 rho g) (ev a1 rho g)
  end.

Lemma ev_com A r r' a t b rho g :
  ev (com A r r' a t b) rho g
  = if satb (dval rho) a then ev t (bcons (deval rho r') rho) g
    else coev A (bcons (deval rho r') rho) g (ev b rho g).
Proof. now destruct A. Qed.

(** * Types as predicates *)

Fixpoint sty (A : ty) (rho : nat -> bool) (g : nat -> value) (v : value) :
  Prop :=
  match A with
  | TBool => v = vtrue \/ v = vfalse
  | TPath A a0 a1 =>
      v = vpath (ev a0 rho g) (ev a1 rho g) /\
      sty A (bcons false rho) g (ev a0 rho g) /\
      sty A (bcons true rho) g (ev a1 rho g)
  end.

(** The element of a type that [com] gives when its cofibration fails,
    for the base [vtrue]. *)
Definition canon (A : ty) (rho : nat -> bool) (g : nat -> value) : value :=
  coev A rho g vtrue.

Definition sctx (Gamma : list ty) (rho : nat -> bool) (g : nat -> value) :
  Prop :=
  forall n A, in_ctx Gamma n A -> sty A rho g (g n).

(** * Examples *)

Example ev_if_true :
  ev (tif TBool ttrue tfalse ttrue) (fun _ => false) (fun _ => vjunk) = vfalse.
Proof. reflexivity. Qed.

(** The constant path at [true] is the pair of its endpoints. *)
Example ev_refl_true :
  ev (plam ttrue) (fun _ => false) (fun _ => vjunk) = vpath vtrue vtrue.
Proof. reflexivity. Qed.

(** A path type is the singleton of its endpoints. *)
Example sty_path_true :
  sty (TPath TBool ttrue ttrue) (fun _ => false) (fun _ => vjunk)
    (vpath vtrue vtrue).
Proof. simpl; auto. Qed.

(** Coercion of [false] along [bool] is [false]. *)
Example ev_coe_false :
  ev (coe TBool d0 d1 tfalse) (fun _ => false) (fun _ => vjunk) = vfalse.
Proof. reflexivity. Qed.
