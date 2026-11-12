(** Syntax of the Cartesian interval and its cofibrations: dimension
    terms, cofibrations closed under equality, disjunction and
    universal quantification over the interval, and the parallel
    substitution of dimension terms for dimension variables, the
    weakening of a context of cofibrations, and the substitutions that
    insert a variable at index 1, exchange indices 0 and 1 and pin
    index 1, which the Kan operation of path types uses (§2.10,
    pp. 446–447). Their laws are in [SyntaxLaws.v].

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension terms, p. 436) and §2.4 (the
    rules for cofibrations, p. 438), with the σ-calculus operations of
    Abadi, Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991,
    the authors' version of 31 May 1991, §3.1, pp. 10–11: cons [a · s],
    shift and the lifting [1 · (s ∘ ↑)] of its rule Abs, here functions
    on indices rather than explicit substitutions).

    Dimension variables are unscoped de Bruijn indices, as in the
    dependent ladder; [call] binds index 0. The paper's dimension
    context [Ψ] is left implicit: a cofibration is well formed in any
    context that covers its free indices, so the rules need no scoping
    premises. A renaming is the substitution of variables for variables,
    so only substitution is defined. Conjunction is not a connective, as
    in the paper: it is the comma of a formula context.

    System: CartesianInterval. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.

(** * Dimension terms and cofibrations *)

(** [r ::= 0 | 1 | x], the paper's §2.3. *)
Inductive dim : Type :=
| d0 : dim
| d1 : dim
| dvar : nat -> dim.

(** [α ::= r = r' | α ∨ α | ∀x:𝕀. α], the paper's §2.4. *)
Inductive cof : Type :=
| ceq : dim -> dim -> cof
| cor : cof -> cof -> cof
| call : cof -> cof.

(** The false and the true cofibration. *)
Definition cbot : cof := ceq d0 d1.
Definition ctop : cof := ceq d0 d0.

(** * Substitution *)

Definition dsubst (sigma : nat -> dim) (r : dim) : dim :=
  match r with
  | d0 => d0
  | d1 => d1
  | dvar n => sigma n
  end.

(** Extend a substitution with a dimension term for index 0. *)
Definition dscons (r : dim) (sigma : nat -> dim) (n : nat) : dim :=
  match n with
  | 0 => r
  | S m => sigma m
  end.

(** The substitution that shifts every index up by one. *)
Definition dshift (n : nat) : dim := dvar (S n).

(** Lift a substitution under one binder. *)
Definition dup (sigma : nat -> dim) : nat -> dim :=
  dscons (dvar 0) (fun n => dsubst dshift (sigma n)).

Fixpoint csubst (sigma : nat -> dim) (a : cof) : cof :=
  match a with
  | ceq r s => ceq (dsubst sigma r) (dsubst sigma s)
  | cor a b => cor (csubst sigma a) (csubst sigma b)
  | call a => call (csubst (dup sigma) a)
  end.

(** Weaken a dimension term and a cofibration by one dimension
    variable. *)
Definition dshift_dim (r : dim) : dim := dsubst dshift r.
Definition cshift (a : cof) : cof := csubst dshift a.

(** Substitute [r] for index 0 and shift the rest down: the paper's
    [α⟨r/x⟩]. *)
Definition csubst1 (r : dim) (a : cof) : cof := csubst (dscons r dvar) a.

Example csubst1_example :
  csubst1 d1 (call (cor (ceq (dvar 0) (dvar 1)) (ceq (dvar 2) d0)))
  = call (cor (ceq (dvar 0) d1) (ceq (dvar 1) d0)).
Proof. reflexivity. Qed.

(** * Contexts of cofibrations, and two renamings *)

(** Weaken the cofibrations of a context by one dimension variable, to
    go under a binder of a dimension. *)
Definition cshift_ctx (phi : list cof) : list cof := map cshift phi.

(** Insert a dimension variable at index 1. *)
Definition dins1 (n : nat) : dim :=
  match n with
  | 0 => dvar 0
  | S k => dvar (S (S k))
  end.

(** Exchange indices 0 and 1. *)
Definition dswap (n : nat) : dim :=
  match n with
  | 0 => dvar 1
  | 1 => dvar 0
  | n => dvar n
  end.

(** Give index 1 the value [c], and fix the others. *)
Definition dpin1 (c : dim) (n : nat) : dim :=
  match n with 1 => c | n => dvar n end.
