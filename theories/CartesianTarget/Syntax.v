(** Syntax of C5, C4 with natural numbers, the empty type, unit,
    binary sums and an identity type whose J computes judgmentally:
    C4's types and terms over C1a-Conj's cofibrations, with these types,
    their elements and eliminators, and their codes in every universe;
    the substitution of dimension terms for dimension variables, the
    renaming and substitution of terms for term variables, and the
    contexts the judgments use.

    Source: Written here, following C4's [Syntax.v]
    (CartesianUniverses), whose types and terms these extend, and
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.14 (strict
    natural numbers, pp. 451–452) and §2.16 (identity types,
    pp. 453–455). The empty type, unit and binary sums are D5's
    (MLTTTarget's DeclarativeTyping.v), with its codes [cempty l],
    [cunit l] and [csum a b]; their injections, unlike D5's, carry no
    summands, as C4's pairs carry no family.

    The cofibrations are C1a-Conj's, whose conjunction and equality of
    interprovable cofibrations §2.16 adds (p. 454): an element
    [idpair α p] of [TId A a0 a1] is the paper's [(α, p)], a path [p]
    from [a0] to [a1] with a cofibration [α] under which [p] is the
    constant path. The paper's [J_{u.C}(p, c)] is [idJ A C c p], whose
    equation with transport and the contractibility of singletons
    (p. 454) applies to a pair [(α, p)] only, since an element of an
    identity type has no projections; unlike the paper's, it carries
    the type [A] of the identity type, which that equation's
    composition in [A] needs (decisions.md, 2026-11-07).

    Binders are C4's. The motive [C] of [natrec C z s n], [emptyrec C e]
    and [sumrec C l r s] binds a term variable, index 0, of the
    eliminated type; the step [s] of [natrec] binds two, the
    predecessor, index 1, and the result of the recursion on it,
    index 0; the branches [l] and [r] of [sumrec] bind the injected
    term, index 0; the motive [C] of [idJ A C c p] binds one, index 0,
    of the singleton type [Σ x:A. Id A x a1]. The code [csum a b]
    binds nothing, nor does [cid a a0 a1], whose [a] codes the type of
    [a0] and [a1].

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Export Renamings.
From Loquat.CartesianInterval_Conj Require Export Syntax.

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
| TNat : ty
| TEmpty : ty
| TUnit : ty
| TSum : ty -> ty -> ty
| TId : ty -> tm -> tm -> ty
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
| clift : tm -> tm
| tzero : tm
| tsucc : tm -> tm
| natrec : ty -> tm -> tm -> tm -> tm
| emptyrec : ty -> tm -> tm
| tstar : tm
| tinl : tm -> tm
| tinr : tm -> tm
| sumrec : ty -> tm -> tm -> tm -> tm
| idpair : cof -> tm -> tm
| idJ : ty -> ty -> tm -> tm -> tm
| cnat : nat -> tm
| cempty : nat -> tm
| cunit : nat -> tm
| csum : tm -> tm -> tm
| cid : tm -> tm -> tm -> tm.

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
  | TNat => TNat
  | TEmpty => TEmpty
  | TUnit => TUnit
  | TSum A B => TSum (ty_dsubst sigma A) (ty_dsubst sigma B)
  | TId A a0 a1 => TId (ty_dsubst sigma A) (tm_dsubst sigma a0) (tm_dsubst sigma a1)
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
  | tzero => tzero
  | tsucc t => tsucc (tm_dsubst sigma t)
  | natrec C z s n =>
      natrec (ty_dsubst sigma C) (tm_dsubst sigma z) (tm_dsubst sigma s)
        (tm_dsubst sigma n)
  | emptyrec C e => emptyrec (ty_dsubst sigma C) (tm_dsubst sigma e)
  | tstar => tstar
  | tinl t => tinl (tm_dsubst sigma t)
  | tinr t => tinr (tm_dsubst sigma t)
  | sumrec C l r s =>
      sumrec (ty_dsubst sigma C) (tm_dsubst sigma l) (tm_dsubst sigma r)
        (tm_dsubst sigma s)
  | idpair a p => idpair (csubst sigma a) (tm_dsubst sigma p)
  | idJ A C c p =>
      idJ (ty_dsubst sigma A) (ty_dsubst sigma C) (tm_dsubst sigma c)
        (tm_dsubst sigma p)
  | cnat l => cnat l
  | cempty l => cempty l
  | cunit l => cunit l
  | csum a b => csum (tm_dsubst sigma a) (tm_dsubst sigma b)
  | cid a a0 a1 => cid (tm_dsubst sigma a) (tm_dsubst sigma a0) (tm_dsubst sigma a1)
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
  | TNat => TNat
  | TEmpty => TEmpty
  | TUnit => TUnit
  | TSum A B => TSum (ty_ren xi A) (ty_ren xi B)
  | TId A a0 a1 => TId (ty_ren xi A) (tm_ren xi a0) (tm_ren xi a1)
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
  | tzero => tzero
  | tsucc t => tsucc (tm_ren xi t)
  | natrec C z s n =>
      natrec (ty_ren (up_ren xi) C) (tm_ren xi z) (tm_ren (up_ren (up_ren xi)) s)
        (tm_ren xi n)
  | emptyrec C e => emptyrec (ty_ren (up_ren xi) C) (tm_ren xi e)
  | tstar => tstar
  | tinl t => tinl (tm_ren xi t)
  | tinr t => tinr (tm_ren xi t)
  | sumrec C l r s =>
      sumrec (ty_ren (up_ren xi) C) (tm_ren (up_ren xi) l) (tm_ren (up_ren xi) r)
        (tm_ren xi s)
  | idpair a p => idpair a (tm_ren xi p)
  | idJ A C c p =>
      idJ (ty_ren xi A) (ty_ren (up_ren xi) C) (tm_ren xi c) (tm_ren xi p)
  | cnat l => cnat l
  | cempty l => cempty l
  | cunit l => cunit l
  | csum a b => csum (tm_ren xi a) (tm_ren xi b)
  | cid a a0 a1 => cid (tm_ren xi a) (tm_ren xi a0) (tm_ren xi a1)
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
  | TNat => TNat
  | TEmpty => TEmpty
  | TUnit => TUnit
  | TSum A B => TSum (ty_subst tau A) (ty_subst tau B)
  | TId A a0 a1 => TId (ty_subst tau A) (tm_subst tau a0) (tm_subst tau a1)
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
  | tzero => tzero
  | tsucc t => tsucc (tm_subst tau t)
  | natrec C z s n =>
      natrec (ty_subst (up tau) C) (tm_subst tau z) (tm_subst (up (up tau)) s)
        (tm_subst tau n)
  | emptyrec C e => emptyrec (ty_subst (up tau) C) (tm_subst tau e)
  | tstar => tstar
  | tinl t => tinl (tm_subst tau t)
  | tinr t => tinr (tm_subst tau t)
  | sumrec C l r s =>
      sumrec (ty_subst (up tau) C) (tm_subst (up tau) l) (tm_subst (up tau) r)
        (tm_subst tau s)
  | idpair a p => idpair a (tm_subst tau p)
  | idJ A C c p =>
      idJ (ty_subst tau A) (ty_subst (up tau) C) (tm_subst tau c) (tm_subst tau p)
  | cnat l => cnat l
  | cempty l => cempty l
  | cunit l => cunit l
  | csum a b => csum (tm_subst tau a) (tm_subst tau b)
  | cid a a0 a1 => cid (tm_subst tau a) (tm_subst tau a0) (tm_subst tau a1)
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

(** A substitution of terms passes under the two binders of the step of
    [natrec] and the binder of each branch of [sumrec]. *)
Example natrec_subst_example :
  tm_subst1 tzero
    (natrec TNat (var 0) (tsucc (var 2)) (sumrec TNat (var 0) (var 1) (tinl (var 0))))
  = natrec TNat tzero (tsucc tzero) (sumrec TNat (var 0) tzero (tinl tzero)).
Proof. reflexivity. Qed.

(** A substitution of dimension terms acts on the cofibration of an
    element of an identity type, and a renaming leaves it. *)
Example idpair_dsubst_example :
  tm_dsubst1 d1 (idpair (cand (ceq (dvar 0) d1) (ceq (dvar 1) d0)) (plam (var 0)))
  = idpair (cand (ceq d1 d1) (ceq (dvar 0) d0)) (plam (var 0)).
Proof. reflexivity. Qed.

(** A renaming passes under the binder of the motive of [idJ] only. *)
Example idJ_ren_example :
  tm_ren S (idJ TNat (TId TNat (fst (var 0)) (var 1)) (var 0) (var 1))
  = idJ TNat (TId TNat (fst (var 0)) (var 2)) (var 1) (var 2).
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
