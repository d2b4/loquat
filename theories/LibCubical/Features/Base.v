(** The base of the feature pilot's syntax: the sorts of types and
    terms, the term variables, and the six operations every former
    gives a clause of, the substitution of dimension terms, the renaming
    of term variables and the substitution of terms on each sort, with
    the lifting of a substitution of terms under a term binder and
    under a dimension binder; and the operations the typing rules read,
    derived from the base: the single substitutions, the shift by a
    dimension, and a variable's type in a context. A product's syntax
    is a closed inductive type, and its rows of these module types give its constructors and their
    clauses.

    Source: Written here, following C5's [Syntax.v] (CartesianTarget),
    whose operations these are, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution, p. 436). Part (p4) of the reuse plan,
    version (ii): one module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Interval.

Module Type Base (Import I : Interval).
  Parameter Inline ty tm : Type.
  Parameter Inline var : nat -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline tm_dsubst_var : forall sigma n, tm_dsubst sigma (var n) = var n.
  Parameter Inline tm_ren_var : forall xi n, tm_ren xi (var n) = var (xi n).
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline tm_subst_var : forall tau n, tm_subst tau (var n) = tau n.
  (** A substitution of terms lifted under a term binder and under a
      dimension binder. *)
  Definition up (tau : nat -> tm) (n : nat) : tm :=
    match n with 0 => var 0 | S m => tm_ren S (tau m) end.
  Definition dlift (tau : nat -> tm) (n : nat) : tm := tm_dsubst dshift (tau n).
End Base.

(** * Operations derived from the base

    The typing rules' single substitutions of a term and of a dimension
    term for index 0, the shift of types, terms and contexts past a
    dimension binder, and [in_ctx Γ n A], variable [n] of type [A] in
    [Γ], weakened past the entries after it. *)
Module BaseDefs (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I).
  Definition scons (u : tm) (tau : nat -> tm) (n : nat) : tm :=
    match n with 0 => u | S m => tau m end.
  Definition ty_subst1 (u : tm) (C : ty) : ty := ty_subst (scons u var) C.
  Definition tm_subst1 (u : tm) (t : tm) : tm := tm_subst (scons u var) t.
  Definition ty_dsubst1 (r : dim) (A : ty) : ty := ty_dsubst (dscons r dvar) A.
  Definition tm_dsubst1 (r : dim) (t : tm) : tm := tm_dsubst (dscons r dvar) t.
  Definition ty_dshift (A : ty) : ty := ty_dsubst dshift A.
  Definition tm_dshift (t : tm) : tm := tm_dsubst dshift t.
  Definition dshift_ctx (Gamma : list ty) : list ty := List.map ty_dshift Gamma.
  Inductive in_ctx : list ty -> nat -> ty -> Prop :=
  | in_here Gamma A : in_ctx (A :: Gamma) 0 (ty_ren S A)
  | in_there Gamma A B n :
      in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).
End BaseDefs.

Module Type BaseDefsT (I : Interval) (D : IntervalDefsT I) (B : Base I).
  Include BaseDefs I D B.
End BaseDefsT.
