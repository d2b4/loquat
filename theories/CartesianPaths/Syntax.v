(** Syntax of C1b, Cartesian cubical type theory with path types and
    Kan composition over booleans: types, terms, the substitution of
    dimension terms for dimension variables, and the renaming and
    substitution of terms for term variables.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4 (abort and systems, p. 440), §2.7 (the Kan
    operation [com], pp. 442 and 444), §2.10 (path types, p. 446) and
    §2.13 (booleans, p. 451), with the σ-calculus operations of Abadi,
    Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991, the
    authors' version of 31 May 1991, §3.1, pp. 10–11: cons [a · s],
    shift and the lifting [1 · (s ∘ ↑)] of its rule Abs, here functions
    on indices, for each sort of variables, rather than explicit
    substitutions).

    Two sorts of variables are unscoped de Bruijn indices: dimension
    variables, those of C1a's cofibrations, and term variables. Binders
    of dimensions are the type of a path type ([TPath A a0 a1] is the
    paper's [Path_{x.A}(a0, a1)], with [x] index 0 of [A]), path
    abstraction ([plam t], the paper's [Λx.t]) and the type line and
    tube of [com A r r' α t b], the paper's
    [com^{z:r→r'}_A (α ↦ z.t)(b)], with [z] index 0 of [A] and [t]. The
    only binder of terms is the motive of [tif C u v1 v2], the paper's
    [if_{x.C}(u, v1, v2)]. A system [tsplit α t β u] is the paper's
    [[α ↦ t, β ↦ u]]. Types have no systems and no [abort]: without
    universes or Glue, no type is built by cases on a cofibration, and
    the typing rules state directly that types agree under [0 = 1].

    System: CartesianPaths. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Export Renamings.
From Loquat.CartesianInterval Require Export SyntaxLaws.

(** * Types and terms *)

Inductive ty : Type :=
| TBool : ty
| TPath : ty -> tm -> tm -> ty
with tm : Type :=
| var : nat -> tm
| ttrue : tm
| tfalse : tm
| tif : ty -> tm -> tm -> tm -> tm
| plam : tm -> tm
| papp : tm -> dim -> tm
| com : ty -> dim -> dim -> cof -> tm -> tm -> tm
| abort : tm
| tsplit : cof -> tm -> cof -> tm -> tm.

(** * Substitution of dimension terms *)

Fixpoint ty_dsubst (sigma : nat -> dim) (A : ty) : ty :=
  match A with
  | TBool => TBool
  | TPath A a0 a1 =>
      TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1)
  end
with tm_dsubst (sigma : nat -> dim) (t : tm) : tm :=
  match t with
  | var n => var n
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_dsubst sigma C) (tm_dsubst sigma u) (tm_dsubst sigma v1)
        (tm_dsubst sigma v2)
  | plam t => plam (tm_dsubst (dup sigma) t)
  | papp t r => papp (tm_dsubst sigma t) (dsubst sigma r)
  | com A r r' a t b =>
      com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
        (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b)
  | abort => abort
  | tsplit a t b u =>
      tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b)
        (tm_dsubst sigma u)
  end.

(** Weakening by one dimension variable. *)
Definition ty_dshift (A : ty) : ty := ty_dsubst dshift A.
Definition tm_dshift (t : tm) : tm := tm_dsubst dshift t.

(** The paper's [A⟨r/x⟩] and [t⟨r/x⟩], for index 0. *)
Definition ty_dsubst1 (r : dim) (A : ty) : ty := ty_dsubst (dscons r dvar) A.
Definition tm_dsubst1 (r : dim) (t : tm) : tm := tm_dsubst (dscons r dvar) t.

(** * Renaming of term variables *)

Fixpoint ty_ren (xi : nat -> nat) (A : ty) : ty :=
  match A with
  | TBool => TBool
  | TPath A a0 a1 => TPath (ty_ren xi A) (tm_ren xi a0) (tm_ren xi a1)
  end
with tm_ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var n => var (xi n)
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_ren (up_ren xi) C) (tm_ren xi u) (tm_ren xi v1) (tm_ren xi v2)
  | plam t => plam (tm_ren xi t)
  | papp t r => papp (tm_ren xi t) r
  | com A r r' a t b => com (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b)
  | abort => abort
  | tsplit a t b u => tsplit a (tm_ren xi t) b (tm_ren xi u)
  end.

(** * Substitution of terms *)

Definition scons (u : tm) (tau : nat -> tm) (n : nat) : tm :=
  match n with
  | 0 => u
  | S m => tau m
  end.

(** Lift a substitution of terms under a binder of a term variable, and
    under a binder of a dimension variable. *)
Definition up (tau : nat -> tm) : nat -> tm :=
  scons (var 0) (fun n => tm_ren S (tau n)).
Definition dlift (tau : nat -> tm) : nat -> tm := fun n => tm_dshift (tau n).

Fixpoint ty_subst (tau : nat -> tm) (A : ty) : ty :=
  match A with
  | TBool => TBool
  | TPath A a0 a1 =>
      TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1)
  end
with tm_subst (tau : nat -> tm) (t : tm) : tm :=
  match t with
  | var n => tau n
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_subst (up tau) C) (tm_subst tau u) (tm_subst tau v1)
        (tm_subst tau v2)
  | plam t => plam (tm_subst (dlift tau) t)
  | papp t r => papp (tm_subst tau t) r
  | com A r r' a t b =>
      com (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t)
        (tm_subst tau b)
  | abort => abort
  | tsplit a t b u => tsplit a (tm_subst tau t) b (tm_subst tau u)
  end.

(** The paper's [C[u/x]], for index 0. *)
Definition ty_subst1 (u : tm) (C : ty) : ty := ty_subst (scons u var) C.

Example ty_subst1_example :
  ty_subst1 ttrue (TPath TBool (var 0) (tif TBool (var 0) tfalse ttrue))
  = TPath TBool ttrue (tif TBool ttrue tfalse ttrue).
Proof. reflexivity. Qed.

(** * Derived Kan operations *)

(** Coercion along a line of types, the composition with an empty
    tube (the paper's §2.7, p. 444). *)
Definition coe (A : ty) (r r' : dim) (b : tm) : tm := com A r r' cbot abort b.

(** Homogeneous composition, in a type that does not depend on the
    direction of composition. *)
Definition hcom (A : ty) (r r' : dim) (a : cof) (t b : tm) : tm :=
  com (ty_dshift A) r r' a t b.
