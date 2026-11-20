(** The syntax of the feature pilot in its version of one syntax indexed
    by a feature record: the feature record, the carriers of an
    interval and version (i)'s class of its operations at them, so that
    no feature names C1a's or C1a-Conj's interval, and a switch for
    each optional former (the booleans, Π, the universes);
    the types and terms of every feature set, each constructor of an
    optional former guarded by its switch, as a boolean equation; and
    the substitution of dimension terms and the renaming of term
    variables, whose clauses carry the guards unchanged. Kan
    composition and the variables are the base, and have no guard; a
    code of the universes takes the guards of both its formers. A
    product is a feature set, and an absent former's constructors stay
    in its syntax with a guard that cannot hold.

    Source: Written here, following C5's [Syntax.v] (CartesianTarget),
    whose constructors and clauses at these formers these are, and
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution, p. 436). Part (p4) of the reuse plan,
    version (iii): one syntax indexed by a feature record.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Export Renamings.
From Loquat.LibCubical.FeatureClasses Require Export Interval.

(** * Feature sets

    A guard [On b] holds when the switch [b] is on. Its proofs are
    equations of booleans, so that [f_equal] treats a guard as any
    argument; a guard in [SProp] is not a type, and [f_equal] leaves
    every guarded case. *)
Definition On (b : bool) : Prop := b = true.

Record Features := {
  fdim : Type;
  fcof : Type;
  fint : Interval fdim fcof;
  has_bool : bool;
  has_pi : bool;
  has_univ : bool }.

(** A feature set's interval is found as an instance. *)
#[export] Existing Instance fint.

(** * Types and terms *)

Section Syntax.
Context (F : Features).
Local Notation dim := (fdim F).
Local Notation cof := (fcof F).
Local Notation Bool := (On (has_bool F)).
Local Notation Pi := (On (has_pi F)).
Local Notation Univ := (On (has_univ F)).

Inductive ty : Type :=
| TBool : Bool -> ty
| TPi : Pi -> ty -> ty -> ty
| TU : Univ -> nat -> ty
| TEl : Univ -> tm -> ty
with tm : Type :=
| var : nat -> tm
| com : ty -> dim -> dim -> cof -> tm -> tm -> tm
| abort : tm
| tsplit : cof -> tm -> cof -> tm -> tm
| ttrue : Bool -> tm
| tfalse : Bool -> tm
| tif : Bool -> ty -> tm -> tm -> tm -> tm
| lam : Pi -> tm -> tm
| app : Pi -> tm -> tm -> tm
| cU : Univ -> nat -> nat -> tm
| clift : Univ -> tm -> tm
| cbool : Bool -> Univ -> nat -> tm
| cpi : Pi -> Univ -> tm -> tm -> tm.

(** * Substitution of dimension terms *)

Fixpoint ty_dsubst (sigma : nat -> dim) (A : ty) : ty :=
  match A with
  | TBool g => TBool g
  | TPi g A B => TPi g (ty_dsubst sigma A) (ty_dsubst sigma B)
  | TU g l => TU g l
  | TEl g a => TEl g (tm_dsubst sigma a)
  end
with tm_dsubst (sigma : nat -> dim) (t : tm) : tm :=
  match t with
  | var n => var n
  | com A r r' a t b =>
      com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
        (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b)
  | abort => abort
  | tsplit a t b u =>
      tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b)
        (tm_dsubst sigma u)
  | ttrue g => ttrue g
  | tfalse g => tfalse g
  | tif g C u v1 v2 =>
      tif g (ty_dsubst sigma C) (tm_dsubst sigma u) (tm_dsubst sigma v1)
        (tm_dsubst sigma v2)
  | lam g t => lam g (tm_dsubst sigma t)
  | app g t u => app g (tm_dsubst sigma t) (tm_dsubst sigma u)
  | cU g l j => cU g l j
  | clift g a => clift g (tm_dsubst sigma a)
  | cbool g h l => cbool g h l
  | cpi g h a b => cpi g h (tm_dsubst sigma a) (tm_dsubst sigma b)
  end.

(** * Renaming of term variables *)

Fixpoint ty_ren (xi : nat -> nat) (A : ty) : ty :=
  match A with
  | TBool g => TBool g
  | TPi g A B => TPi g (ty_ren xi A) (ty_ren (up_ren xi) B)
  | TU g l => TU g l
  | TEl g a => TEl g (tm_ren xi a)
  end
with tm_ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var n => var (xi n)
  | com A r r' a t b => com (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b)
  | abort => abort
  | tsplit a t b u => tsplit a (tm_ren xi t) b (tm_ren xi u)
  | ttrue g => ttrue g
  | tfalse g => tfalse g
  | tif g C u v1 v2 =>
      tif g (ty_ren (up_ren xi) C) (tm_ren xi u) (tm_ren xi v1) (tm_ren xi v2)
  | lam g t => lam g (tm_ren (up_ren xi) t)
  | app g t u => app g (tm_ren xi t) (tm_ren xi u)
  | cU g l j => cU g l j
  | clift g a => clift g (tm_ren xi a)
  | cbool g h l => cbool g h l
  | cpi g h a b => cpi g h (tm_ren xi a) (tm_ren (up_ren xi) b)
  end.
End Syntax.
Arguments ty_dsubst {F}. Arguments tm_dsubst {F}. Arguments ty_ren {F}. Arguments tm_ren {F}.
