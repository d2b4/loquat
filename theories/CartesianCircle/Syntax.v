(** Syntax of C3, Cartesian cubical type theory with Π, Σ, path and
    Glue types, the circle and Kan composition over booleans: types,
    terms, the
    substitution of dimension terms for dimension variables, the
    renaming and substitution of terms for term variables, and the
    contexts the judgments use.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4 (abort and systems, p. 440), §2.7 (the Kan
    operation [com] and filling, pp. 442 and 444), §2.8 (Σ types,
    p. 445), §2.9 (Π types, p. 446), §2.10 (path types, p. 446), §2.11
    (Glue types, p. 447) and §2.13 (booleans, p. 451), with the
    σ-calculus operations of Abadi, Cardelli, Curien and Lévy (Explicit
    Substitutions, JFP 1991, the authors' version of 31 May 1991, §3.1,
    pp. 10–11: cons [a · s], shift and the lifting [1 · (s ∘ ↑)] of its
    rule Abs, here functions on indices, for each sort of variables,
    rather than explicit substitutions); C2's [Syntax.v]
    (CartesianGlue), itself C1c's with Glue added, with the circle of
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Fig. 2 (p. 4), added.

    Two sorts of variables are unscoped de Bruijn indices: dimension
    variables, those of C1a's cofibrations, and term variables. Binders
    of dimensions are as in C1c: the type of a path type, path
    abstraction ([plam t], the paper's [Λx.t]) and the type line and
    tube of [com A r r' α t b], the paper's
    [com^{z:r→r'}_A (α ↦ z.t)(b)], with [z] index 0 of [A] and [t].
    Binders of terms are the motive of [tif C u v1 v2], the codomain
    [B] of [TPi A B] and [TSigma A B] (the paper's [Πx:A.B] and
    [Σx:A.B]), and the body of [lam t] (the paper's [λx.t]), each with
    [x] index 0. As in the paper, [lam] and [pair] carry no types.
    Types have no systems and no [abort], as in C1b.

    [TGlue α T f B] is the paper's [Glue (α ↦ (T, f)) (B)], whose [T]
    and equivalence [f] live under [α]; [glue α t b] is the paper's
    [glue (α ↦ t)(b)]. The paper writes [unglue(g)]; here [unglue α f g]
    also carries the cofibration and the equivalence of [g]'s type, as
    Sterling and Angiuli's [unglue] takes them as implicit arguments
    (Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 2, p. 4), so that the boundary
    [α ⊢ unglue(g) ≡ f(g)] can be read from the term, as C1c's
    evaluation into untyped closures needs (decided 2026-10-22 by the
    batch that wrote C2's file). None of the three binds a variable.

    [TS1] is Sterling and Angiuli's [S1], [tbase] their [base] and
    [tloop r] their [loop(r)]. [s1ind C b l x] is their
    [ind_S1(C, b, l, x)]: the motive [C] binds a term variable of the
    circle, index 0, and [l], the paper's [λi.l(i)], binds a dimension
    variable, index 0. A composition in [S1] is Sterling and Angiuli's
    [hcom_S1], which their normalization reads as the formal [fhcom]
    (Fig. 10, p. 21); it needs no constructor of its own here.

    System: CartesianCircle. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Export Renamings.
From Loquat.CartesianInterval Require Export SyntaxLaws.

(** * Types and terms *)

Inductive ty : Type :=
| TBool : ty
| TPi : ty -> ty -> ty
| TSigma : ty -> ty -> ty
| TPath : ty -> tm -> tm -> ty
| TGlue : cof -> ty -> tm -> ty -> ty
| TS1 : ty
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
| s1ind : ty -> tm -> tm -> tm -> tm.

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
  end.

(** The paper's [C[u/x]] and [t[u/x]], for index 0. *)
Definition ty_subst1 (u : tm) (C : ty) : ty := ty_subst (scons u var) C.
Definition tm_subst1 (u : tm) (t : tm) : tm := tm_subst (scons u var) t.

Example ty_subst1_example :
  ty_subst1 ttrue (TPi TBool (TPath TBool (var 1) (var 0)))
  = TPi TBool (TPath TBool ttrue (var 0)).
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
