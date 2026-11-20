(** The interval as a parameter of the feature pilot: dimension terms,
    their variables and substitution, its lifting under a dimension
    binder, the shift of every index up by one and how lifting meets
    it, cofibrations and their substitution, with the laws of each that
    the syntax's laws use; the cofibrations the typing rules name
    (equations, the false one, disjunction) and their entailment; and
    the operations derived from them. A product takes it at C1a's or C1a-Conj's
    interval, so that no feature names either.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension substitution and its composition
    law, p. 436); the fields are the operations and laws of C1a's
    [Syntax.v] and [SyntaxLaws.v] (CartesianInterval), as the syntax
    laws of C5's [SyntaxLaws.v] and [SubstLaws.v] (CartesianTarget)
    use them, and the cofibrations and entailment of C1a's
    [Entailment.v] that C5's [Typing.v] reads. Part (p4)
    of the reuse plan, version (i): one class per former, its carriers
    [dim] and [cof] parameters, as every class's are.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Stdlib Require List.

Class Interval (dim cof : Type) := {
  dvar : nat -> dim;
  dsubst : (nat -> dim) -> dim -> dim;
  (** The lifting of a substitution under a dimension binder. *)
  dup : (nat -> dim) -> nat -> dim;
  dshift : nat -> dim;
  csubst : (nat -> dim) -> cof -> cof;
  dsubst_ext : forall sigma tau r,
    (forall n, sigma n = tau n) -> dsubst sigma r = dsubst tau r;
  dup_ext : forall sigma tau,
    (forall n, sigma n = tau n) -> forall n, dup sigma n = dup tau n;
  csubst_ext : forall sigma tau a,
    (forall n, sigma n = tau n) -> csubst sigma a = csubst tau a;
  dsubst_id : forall r, dsubst dvar r = r;
  dup_id : forall n, dup dvar n = dvar n;
  csubst_id : forall a, csubst dvar a = a;
  dsubst_comp : forall sigma tau r,
    dsubst sigma (dsubst tau r) = dsubst (fun n => dsubst sigma (tau n)) r;
  dup_comp : forall sigma tau n,
    dsubst (dup sigma) (dup tau n) = dup (fun m => dsubst sigma (tau m)) n;
  csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a;
  dup_shift : forall sigma n,
    dsubst (dup sigma) (dshift n) = dsubst dshift (sigma n);
  ceq : dim -> dim -> cof;
  cbot : cof;
  cor : cof -> cof -> cof;
  entails : list cof -> cof -> Prop }.

(** * Operations derived from the interval *)

Section IntervalDefs.
Context {dim cof : Type} {HI : Interval dim cof}.
(** A dimension term for index 0, then [sigma]. *)
Definition dscons (r : dim) (sigma : nat -> dim) (n : nat) : dim :=
  match n with 0 => r | S m => sigma m end.
Definition dshift_dim (r : dim) : dim := dsubst dshift r.
Definition cshift (a : cof) : cof := csubst dshift a.
Definition cshift_ctx (phi : list cof) : list cof := List.map cshift phi.
End IntervalDefs.
