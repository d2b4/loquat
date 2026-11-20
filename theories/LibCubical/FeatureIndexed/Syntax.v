(** The syntax of the feature pilot in its version of one syntax indexed
    by a feature record: the feature record, the carriers of an
    interval and version (i)'s class of its operations at them, so that
    no feature names C1a's or C1a-Conj's interval, and a switch for
    each optional former (the booleans, Π, binary sums, the universes);
    the types and terms of every feature set, each constructor of an
    optional former guarded by its switch, as a boolean equation; and
    the substitution of dimension terms, the renaming of term variables
    and the substitution of terms, whose clauses carry the guards
    unchanged; and the operations the typing rules read. Kan
    composition and the variables are the base, and have no guard; a
    code of the universes takes the guards of both its formers. A
    product is a feature set, and an absent former's constructors stay
    in its syntax with a guard that cannot hold.

    Source: Written here, following C5's [Syntax.v] and [KanEquations.v]
    (CartesianTarget), whose constructors, clauses and definitions at
    these formers these are, and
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
  has_sum : bool;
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
Local Notation Sum := (On (has_sum F)).
Local Notation Univ := (On (has_univ F)).

Inductive ty : Type :=
| TBool : Bool -> ty
| TPi : Pi -> ty -> ty -> ty
| TSum : Sum -> ty -> ty -> ty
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
| tinl : Sum -> tm -> tm
| tinr : Sum -> tm -> tm
| sumrec : Sum -> ty -> tm -> tm -> tm -> tm
| cU : Univ -> nat -> nat -> tm
| clift : Univ -> tm -> tm
| cbool : Bool -> Univ -> nat -> tm
| cpi : Pi -> Univ -> tm -> tm -> tm
| csum : Sum -> Univ -> tm -> tm -> tm.

(** * Substitution of dimension terms *)

Fixpoint ty_dsubst (sigma : nat -> dim) (A : ty) : ty :=
  match A with
  | TBool g => TBool g
  | TPi g A B => TPi g (ty_dsubst sigma A) (ty_dsubst sigma B)
  | TSum g A B => TSum g (ty_dsubst sigma A) (ty_dsubst sigma B)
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
  | tinl g t => tinl g (tm_dsubst sigma t)
  | tinr g t => tinr g (tm_dsubst sigma t)
  | sumrec g C l r s =>
      sumrec g (ty_dsubst sigma C) (tm_dsubst sigma l) (tm_dsubst sigma r)
        (tm_dsubst sigma s)
  | cU g l j => cU g l j
  | clift g a => clift g (tm_dsubst sigma a)
  | cbool g h l => cbool g h l
  | cpi g h a b => cpi g h (tm_dsubst sigma a) (tm_dsubst sigma b)
  | csum g h a b => csum g h (tm_dsubst sigma a) (tm_dsubst sigma b)
  end.

(** * Renaming of term variables *)

Fixpoint ty_ren (xi : nat -> nat) (A : ty) : ty :=
  match A with
  | TBool g => TBool g
  | TPi g A B => TPi g (ty_ren xi A) (ty_ren (up_ren xi) B)
  | TSum g A B => TSum g (ty_ren xi A) (ty_ren xi B)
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
  | tinl g t => tinl g (tm_ren xi t)
  | tinr g t => tinr g (tm_ren xi t)
  | sumrec g C l r s =>
      sumrec g (ty_ren (up_ren xi) C) (tm_ren (up_ren xi) l)
        (tm_ren (up_ren xi) r) (tm_ren xi s)
  | cU g l j => cU g l j
  | clift g a => clift g (tm_ren xi a)
  | cbool g h l => cbool g h l
  | cpi g h a b => cpi g h (tm_ren xi a) (tm_ren (up_ren xi) b)
  | csum g h a b => csum g h (tm_ren xi a) (tm_ren xi b)
  end.
(** * Substitution of terms *)

(** A substitution of terms lifted under a term binder and under a
    dimension binder. *)
Definition up_tm (tau : nat -> tm) (n : nat) : tm :=
  match n with 0 => var 0 | S m => tm_ren S (tau m) end.
Definition dlift_tm (tau : nat -> tm) (n : nat) : tm := tm_dsubst dshift (tau n).

Fixpoint ty_subst (tau : nat -> tm) (A : ty) : ty :=
  match A with
  | TBool g => TBool g
  | TPi g A B => TPi g (ty_subst tau A) (ty_subst (up_tm tau) B)
  | TSum g A B => TSum g (ty_subst tau A) (ty_subst tau B)
  | TU g l => TU g l
  | TEl g a => TEl g (tm_subst tau a)
  end
with tm_subst (tau : nat -> tm) (t : tm) : tm :=
  match t with
  | var n => tau n
  | com A r r' a t b =>
      com (ty_subst (dlift_tm tau) A) r r' a (tm_subst (dlift_tm tau) t)
        (tm_subst tau b)
  | abort => abort
  | tsplit a t b u => tsplit a (tm_subst tau t) b (tm_subst tau u)
  | ttrue g => ttrue g
  | tfalse g => tfalse g
  | tif g C u v1 v2 =>
      tif g (ty_subst (up_tm tau) C) (tm_subst tau u) (tm_subst tau v1)
        (tm_subst tau v2)
  | lam g t => lam g (tm_subst (up_tm tau) t)
  | app g t u => app g (tm_subst tau t) (tm_subst tau u)
  | tinl g t => tinl g (tm_subst tau t)
  | tinr g t => tinr g (tm_subst tau t)
  | sumrec g C l r s =>
      sumrec g (ty_subst (up_tm tau) C) (tm_subst (up_tm tau) l)
        (tm_subst (up_tm tau) r) (tm_subst tau s)
  | cU g l j => cU g l j
  | clift g a => clift g (tm_subst tau a)
  | cbool g h l => cbool g h l
  | cpi g h a b => cpi g h (tm_subst tau a) (tm_subst (up_tm tau) b)
  | csum g h a b => csum g h (tm_subst tau a) (tm_subst tau b)
  end.
End Syntax.
Arguments ty_dsubst {F}. Arguments tm_dsubst {F}. Arguments ty_ren {F}. Arguments tm_ren {F}.
Arguments up_tm {F}. Arguments dlift_tm {F}. Arguments ty_subst {F}. Arguments tm_subst {F}.

(** * Operations the typing rules read

    The single substitutions of a term and of a dimension term for
    index 0, the shift past a dimension binder, a variable's type in a
    context, coercion, filling and composition in a Π type, at every
    feature set; Π's composition takes Π's guard. They are in a module
    of their own, since version (i)'s classes, in the same library,
    define the same names. *)
Module Ops.
Section Ops.
Context {F : Features}.
Local Notation ty := (ty F).
Local Notation tm := (tm F).
Local Notation var := (var F).
Local Notation dim := (fdim F).
Local Notation cof := (fcof F).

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

Definition coe (A : ty) (r r' : dim) (b : tm) : tm := com F A r r' cbot (abort F) b.
Definition fill (A : ty) (r : dim) (a : cof) (t b : tm) : tm :=
  com F (ty_dsubst (dup dshift) A) (dshift_dim r) (dvar 0) (cshift a)
    (tm_dsubst (dup dshift) t) (tm_dsubst dshift b).
Definition com_pi (g : On (has_pi F)) (A B0 : ty) (r r' : dim) (a : cof) (t b : tm)
    : tm :=
  let Fl := fill (ty_ren S A) r' cbot (abort F) (var 0) in
  lam F g (com F (ty_subst (scons Fl (fun n => var (S n))) B0) r r' a
             (app F g (tm_ren S t) Fl)
             (app F g (tm_ren S b) (coe (ty_ren S A) r' r (var 0)))).
End Ops.
End Ops.
