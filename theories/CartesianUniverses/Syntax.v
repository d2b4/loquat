(** Syntax of C4, C3 with a cumulative hierarchy of Tarski universes
    with lifts: C3's types and terms with the universe [TU l] and the
    decoding [TEl a] of a code [a], and codes for each of C3's type
    formers and for the universes below; the substitution of dimension
    terms for dimension variables, the renaming and substitution of
    terms for term variables, and the contexts the judgments use.

    Source: Written here, following C3's [Syntax.v] (CartesianCircle),
    whose types and terms these extend, and Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.12 (Universes, pp. 449–450), whose
    universes are closed under Glue types, so that the composition of
    the universe is a Glue type. The paper elides [El]; here the
    universes are à la Tarski, with D3's codes and lifts
    (MLTTUniverses' DeclarativeTyping.v): [cU l j] is the code in
    [U l] of [U j], for [j < l], [cbool l] and [cs1 l] the codes of
    [bool] and the circle in [U l], and [clift a] takes a code of [U l]
    to one of [U (S l)].

    Binders are C3's, and the codes bind as the types they code: the
    codomain [b] of [cpi a b] and [csigma a b] binds a term variable,
    index 0, and the line [a] of [cpath a a0 a1] a dimension variable,
    index 0. [cglue α t f b] codes [TGlue α T f B], its [t] a code
    under [α]; unlike a type, a code can be a system, a [tsplit] of
    codes, so the composition of the universe can glue along a system
    of codes over [α ∨ r = r'], as the paper's does (§2.12, p. 450).
    The universes are cumulative only through [clift], as D3's.

    System: CartesianUniverses. Layer: syntax.
    Dependencies: CartesianInterval.Syntax, LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Export Renamings.
From Loquat.CartesianInterval Require Export Syntax.

(** * Types and terms *)

Inductive ty : Type :=
| TBool : ty
| TPi : ty -> ty -> ty
| TSigma : ty -> ty -> ty
| TPath : ty -> tm -> tm -> ty
| TGlue : cof -> ty -> tm -> ty -> ty
| TS1 : ty
| TU : nat -> ty
| TEl : tm -> ty
with tm : Type :=
| var : nat -> tm
| ttrue : tm
| tfalse : tm
| tif : ty -> tm -> tm -> tm -> tm
| lam : tm -> tm
| app : tm -> tm -> tm
| pair : tm -> tm -> tm
| fst : tm -> tm
| snd : tm -> tm
| plam : tm -> tm
| papp : tm -> dim -> tm
| com : ty -> dim -> dim -> cof -> tm -> tm -> tm
| abort : tm
| tsplit : cof -> tm -> cof -> tm -> tm
| glue : cof -> tm -> tm -> tm
| unglue : cof -> tm -> tm -> tm
| tbase : tm
| tloop : dim -> tm
| s1ind : ty -> tm -> tm -> tm -> tm
| cU : nat -> nat -> tm
| cbool : nat -> tm
| cs1 : nat -> tm
| cpi : tm -> tm -> tm
| csigma : tm -> tm -> tm
| cpath : tm -> tm -> tm -> tm
| cglue : cof -> tm -> tm -> tm -> tm
| clift : tm -> tm.

(** * Substitution of dimension terms *)

Fixpoint ty_dsubst (sigma : nat -> dim) (A : ty) : ty :=
  match A with
  | TBool => TBool
  | TPi A B => TPi (ty_dsubst sigma A) (ty_dsubst sigma B)
  | TSigma A B => TSigma (ty_dsubst sigma A) (ty_dsubst sigma B)
  | TPath A a0 a1 =>
      TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1)
  | TGlue a T f B =>
      TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B)
  | TS1 => TS1
  | TU l => TU l
  | TEl a => TEl (tm_dsubst sigma a)
  end
with tm_dsubst (sigma : nat -> dim) (t : tm) : tm :=
  match t with
  | var n => var n
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_dsubst sigma C) (tm_dsubst sigma u) (tm_dsubst sigma v1)
        (tm_dsubst sigma v2)
  | lam t => lam (tm_dsubst sigma t)
  | app t u => app (tm_dsubst sigma t) (tm_dsubst sigma u)
  | pair t u => pair (tm_dsubst sigma t) (tm_dsubst sigma u)
  | fst t => fst (tm_dsubst sigma t)
  | snd t => snd (tm_dsubst sigma t)
  | plam t => plam (tm_dsubst (dup sigma) t)
  | papp t r => papp (tm_dsubst sigma t) (dsubst sigma r)
  | com A r r' a t b =>
      com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
        (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b)
  | abort => abort
  | tsplit a t b u =>
      tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b)
        (tm_dsubst sigma u)
  | glue a t b => glue (csubst sigma a) (tm_dsubst sigma t) (tm_dsubst sigma b)
  | unglue a f g => unglue (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g)
  | tbase => tbase
  | tloop r => tloop (dsubst sigma r)
  | s1ind C b l x =>
      s1ind (ty_dsubst sigma C) (tm_dsubst sigma b) (tm_dsubst (dup sigma) l)
        (tm_dsubst sigma x)
  | cU l j => cU l j
  | cbool l => cbool l
  | cs1 l => cs1 l
  | cpi a b => cpi (tm_dsubst sigma a) (tm_dsubst sigma b)
  | csigma a b => csigma (tm_dsubst sigma a) (tm_dsubst sigma b)
  | cpath a a0 a1 =>
      cpath (tm_dsubst (dup sigma) a) (tm_dsubst sigma a0) (tm_dsubst sigma a1)
  | cglue c t f b =>
      cglue (csubst sigma c) (tm_dsubst sigma t) (tm_dsubst sigma f) (tm_dsubst sigma b)
  | clift a => clift (tm_dsubst sigma a)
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
  | TPi A B => TPi (ty_ren xi A) (ty_ren (up_ren xi) B)
  | TSigma A B => TSigma (ty_ren xi A) (ty_ren (up_ren xi) B)
  | TPath A a0 a1 => TPath (ty_ren xi A) (tm_ren xi a0) (tm_ren xi a1)
  | TGlue a T f B => TGlue a (ty_ren xi T) (tm_ren xi f) (ty_ren xi B)
  | TS1 => TS1
  | TU l => TU l
  | TEl a => TEl (tm_ren xi a)
  end
with tm_ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var n => var (xi n)
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_ren (up_ren xi) C) (tm_ren xi u) (tm_ren xi v1) (tm_ren xi v2)
  | lam t => lam (tm_ren (up_ren xi) t)
  | app t u => app (tm_ren xi t) (tm_ren xi u)
  | pair t u => pair (tm_ren xi t) (tm_ren xi u)
  | fst t => fst (tm_ren xi t)
  | snd t => snd (tm_ren xi t)
  | plam t => plam (tm_ren xi t)
  | papp t r => papp (tm_ren xi t) r
  | com A r r' a t b => com (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b)
  | abort => abort
  | tsplit a t b u => tsplit a (tm_ren xi t) b (tm_ren xi u)
  | glue a t b => glue a (tm_ren xi t) (tm_ren xi b)
  | unglue a f g => unglue a (tm_ren xi f) (tm_ren xi g)
  | tbase => tbase
  | tloop r => tloop r
  | s1ind C b l x =>
      s1ind (ty_ren (up_ren xi) C) (tm_ren xi b) (tm_ren xi l) (tm_ren xi x)
  | cU l j => cU l j
  | cbool l => cbool l
  | cs1 l => cs1 l
  | cpi a b => cpi (tm_ren xi a) (tm_ren (up_ren xi) b)
  | csigma a b => csigma (tm_ren xi a) (tm_ren (up_ren xi) b)
  | cpath a a0 a1 => cpath (tm_ren xi a) (tm_ren xi a0) (tm_ren xi a1)
  | cglue c t f b => cglue c (tm_ren xi t) (tm_ren xi f) (tm_ren xi b)
  | clift a => clift (tm_ren xi a)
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
  | TPi A B => TPi (ty_subst tau A) (ty_subst (up tau) B)
  | TSigma A B => TSigma (ty_subst tau A) (ty_subst (up tau) B)
  | TPath A a0 a1 =>
      TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1)
  | TGlue a T f B => TGlue a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B)
  | TS1 => TS1
  | TU l => TU l
  | TEl a => TEl (tm_subst tau a)
  end
with tm_subst (tau : nat -> tm) (t : tm) : tm :=
  match t with
  | var n => tau n
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_subst (up tau) C) (tm_subst tau u) (tm_subst tau v1)
        (tm_subst tau v2)
  | lam t => lam (tm_subst (up tau) t)
  | app t u => app (tm_subst tau t) (tm_subst tau u)
  | pair t u => pair (tm_subst tau t) (tm_subst tau u)
  | fst t => fst (tm_subst tau t)
  | snd t => snd (tm_subst tau t)
  | plam t => plam (tm_subst (dlift tau) t)
  | papp t r => papp (tm_subst tau t) r
  | com A r r' a t b =>
      com (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t)
        (tm_subst tau b)
  | abort => abort
  | tsplit a t b u => tsplit a (tm_subst tau t) b (tm_subst tau u)
  | glue a t b => glue a (tm_subst tau t) (tm_subst tau b)
  | unglue a f g => unglue a (tm_subst tau f) (tm_subst tau g)
  | tbase => tbase
  | tloop r => tloop r
  | s1ind C b l x =>
      s1ind (ty_subst (up tau) C) (tm_subst tau b) (tm_subst (dlift tau) l)
        (tm_subst tau x)
  | cU l j => cU l j
  | cbool l => cbool l
  | cs1 l => cs1 l
  | cpi a b => cpi (tm_subst tau a) (tm_subst (up tau) b)
  | csigma a b => csigma (tm_subst tau a) (tm_subst (up tau) b)
  | cpath a a0 a1 =>
      cpath (tm_subst (dlift tau) a) (tm_subst tau a0) (tm_subst tau a1)
  | cglue c t f b => cglue c (tm_subst tau t) (tm_subst tau f) (tm_subst tau b)
  | clift a => clift (tm_subst tau a)
  end.

(** The paper's [C[u/x]] and [t[u/x]], for index 0. *)
Definition ty_subst1 (u : tm) (C : ty) : ty := ty_subst (scons u var) C.
Definition tm_subst1 (u : tm) (t : tm) : tm := tm_subst (scons u var) t.

Example ty_subst1_example :
  ty_subst1 ttrue (TPi TBool (TPath TBool (var 1) (var 0)))
  = TPi TBool (TPath TBool ttrue (var 0)).
Proof. reflexivity. Qed.

(** A substitution of terms passes under the binder of a term variable
    of [cpi] and the binder of a dimension variable of [cpath]. *)
Example code_subst_example :
  tm_subst1 (cbool 0) (cpi (var 0) (cpath (var 1) (var 0) (var 0)))
  = cpi (cbool 0) (cpath (cbool 0) (var 0) (var 0)).
Proof. reflexivity. Qed.

(** * Derived Kan operations *)

(** Coercion along a line of types, the composition with an empty
    tube (the paper's §2.7, p. 444). *)
Definition coe (A : ty) (r r' : dim) (b : tm) : tm := com A r r' cbot abort b.

(** Homogeneous composition, in a type that does not depend on the
    direction of composition. *)
Definition hcom (A : ty) (r r' : dim) (a : cof) (t b : tm) : tm :=
  com (ty_dshift A) r r' a t b.

(** Filling, the paper's [fill^{z:r→y}_A (α ↦ z.t)(b)] (§2.7, p. 442):
    the composition from [r] to a fresh dimension variable [y], here
    index 0, past which the line [A], the tube [t] and the base [b] are
    weakened. *)
Definition fill (A : ty) (r : dim) (a : cof) (t b : tm) : tm :=
  com (ty_dsubst (dup dshift) A) (dshift_dim r) (dvar 0) (cshift a)
    (tm_dsubst (dup dshift) t) (tm_dshift b).

(** * Contexts *)

(** [in_ctx Γ n A]: variable [n] has type [A] in [Γ], weakened past the
    entries after it. *)
Inductive in_ctx : list ty -> nat -> ty -> Prop :=
| in_here Gamma A : in_ctx (A :: Gamma) 0 (ty_ren S A)
| in_there Gamma A B n :
    in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).

(** Weaken the types of a context by one dimension variable, to go
    under a binder of a dimension, as C1a's [cshift_ctx] weakens its
    cofibrations. *)
Definition dshift_ctx (Gamma : list ty) : list ty := map ty_dshift Gamma.
