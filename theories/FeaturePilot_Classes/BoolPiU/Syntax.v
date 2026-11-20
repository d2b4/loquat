(** The syntax of the feature pilot's product of booleans and Π with their
    codes in the universes, over C1a-Conj's interval: its types and terms,
    the substitution of dimension terms, the renaming of term variables and
    the substitution of terms, and its instances of the base's and of each
    former's class, each declared canonical. The closed syntax is in a
    module [S] of its own, since its constructors and operations have the
    names of the classes' methods.

    Source: Written here, following C5's [Syntax.v] (CartesianTarget),
    whose constructors and clauses at these formers these are, and
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution, p. 436). Part (p4) of the reuse plan,
    version (i): one class per former.

    System: FeaturePilot_Classes. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.FeatureClasses Require Import Kan Bool Pi Univ BoolCode PiCode.
From Loquat.FeaturePilot_Classes Require Import Intervals.

Module BoolPiU.
Import C1aConj.

Module S.

(** * Types and terms *)

Inductive ty : Type :=
| TBool : ty
| TPi : ty -> ty -> ty
| TU : nat -> ty
| TEl : tm -> ty
with tm : Type :=
| var : nat -> tm
| com : ty -> dim -> dim -> cof -> tm -> tm -> tm
| abort : tm
| tsplit : cof -> tm -> cof -> tm -> tm
| ttrue : tm
| tfalse : tm
| tif : ty -> tm -> tm -> tm -> tm
| lam : tm -> tm
| app : tm -> tm -> tm
| cU : nat -> nat -> tm
| clift : tm -> tm
| cbool : nat -> tm
| cpi : tm -> tm -> tm.

(** * Substitution of dimension terms *)

Fixpoint ty_dsubst (sigma : nat -> dim) (A : ty) : ty :=
  match A with
  | TBool => TBool
  | TPi A B => TPi (ty_dsubst sigma A) (ty_dsubst sigma B)
  | TU l => TU l
  | TEl a => TEl (tm_dsubst sigma a)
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
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_dsubst sigma C) (tm_dsubst sigma u) (tm_dsubst sigma v1)
        (tm_dsubst sigma v2)
  | lam t => lam (tm_dsubst sigma t)
  | app t u => app (tm_dsubst sigma t) (tm_dsubst sigma u)
  | cU l j => cU l j
  | clift a => clift (tm_dsubst sigma a)
  | cbool l => cbool l
  | cpi a b => cpi (tm_dsubst sigma a) (tm_dsubst sigma b)
  end.

(** * Renaming of term variables *)

Fixpoint ty_ren (xi : nat -> nat) (A : ty) : ty :=
  match A with
  | TBool => TBool
  | TPi A B => TPi (ty_ren xi A) (ty_ren (up_ren xi) B)
  | TU l => TU l
  | TEl a => TEl (tm_ren xi a)
  end
with tm_ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | var n => var (xi n)
  | com A r r' a t b => com (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b)
  | abort => abort
  | tsplit a t b u => tsplit a (tm_ren xi t) b (tm_ren xi u)
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_ren (up_ren xi) C) (tm_ren xi u) (tm_ren xi v1) (tm_ren xi v2)
  | lam t => lam (tm_ren (up_ren xi) t)
  | app t u => app (tm_ren xi t) (tm_ren xi u)
  | cU l j => cU l j
  | clift a => clift (tm_ren xi a)
  | cbool l => cbool l
  | cpi a b => cpi (tm_ren xi a) (tm_ren (up_ren xi) b)
  end.

(** * Substitution of terms *)

Definition up (tau : nat -> tm) (n : nat) : tm :=
  match n with 0 => var 0 | S m => tm_ren S (tau m) end.
Definition dlift (tau : nat -> tm) (n : nat) : tm := tm_dsubst dshift (tau n).

Fixpoint ty_subst (tau : nat -> tm) (A : ty) : ty :=
  match A with
  | TBool => TBool
  | TPi A B0 => TPi (ty_subst tau A) (ty_subst (up tau) B0)
  | TU l => TU l
  | TEl a => TEl (tm_subst tau a)
  end
with tm_subst (tau : nat -> tm) (t : tm) : tm :=
  match t with
  | var n => tau n
  | com A r r' a t b =>
      com (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t) (tm_subst tau b)
  | abort => abort
  | tsplit a t b u => tsplit a (tm_subst tau t) b (tm_subst tau u)
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 =>
      tif (ty_subst (up tau) C) (tm_subst tau u) (tm_subst tau v1) (tm_subst tau v2)
  | lam t => lam (tm_subst (up tau) t)
  | app t u => app (tm_subst tau t) (tm_subst tau u)
  | cU l j => cU l j
  | clift a => clift (tm_subst tau a)
  | cbool l => cbool l
  | cpi a b => cpi (tm_subst tau a) (tm_subst (up tau) b)
  end.

End S.

(** * Instances

  Each clause holds by computation. *)

#[export] Instance base : Base dim S.ty S.tm := {|
  var := S.var; ty_dsubst := S.ty_dsubst; tm_dsubst := S.tm_dsubst;
  ty_ren := S.ty_ren; tm_ren := S.tm_ren; tm_dsubst_var _ _ := eq_refl;
  tm_ren_var _ _ := eq_refl; ty_subst := S.ty_subst; tm_subst := S.tm_subst;
  tm_subst_var _ _ := eq_refl |}.
Canonical Structure base.

#[export] Instance kan : KanSyntax dim cof S.ty S.tm := {|
  com := S.com; abort := S.abort; tsplit := S.tsplit;
  tm_dsubst_com _ _ _ _ _ _ _ := eq_refl; tm_dsubst_abort _ := eq_refl;
  tm_dsubst_tsplit _ _ _ _ _ := eq_refl;
  tm_ren_com _ _ _ _ _ _ _ := eq_refl; tm_ren_abort _ := eq_refl;
  tm_ren_tsplit _ _ _ _ _ := eq_refl;
  tm_subst_com _ _ _ _ _ _ _ := eq_refl; tm_subst_abort _ := eq_refl;
  tm_subst_tsplit _ _ _ _ _ := eq_refl |}.
Canonical Structure kan.

#[export] Instance bool : BoolSyntax dim S.ty S.tm := {|
  TBool := S.TBool; ttrue := S.ttrue; tfalse := S.tfalse; tif := S.tif;
  ty_dsubst_TBool _ := eq_refl; tm_dsubst_ttrue _ := eq_refl;
  tm_dsubst_tfalse _ := eq_refl; tm_dsubst_tif _ _ _ _ _ := eq_refl;
  ty_ren_TBool _ := eq_refl; tm_ren_ttrue _ := eq_refl;
  tm_ren_tfalse _ := eq_refl; tm_ren_tif _ _ _ _ _ := eq_refl;
  ty_subst_TBool _ := eq_refl; tm_subst_ttrue _ := eq_refl;
  tm_subst_tfalse _ := eq_refl; tm_subst_tif _ _ _ _ _ := eq_refl |}.
Canonical Structure bool.

#[export] Instance pi : PiSyntax dim S.ty S.tm := {|
  TPi := S.TPi; lam := S.lam; app := S.app; ty_dsubst_TPi _ _ _ := eq_refl;
  tm_dsubst_lam _ _ := eq_refl; tm_dsubst_app _ _ _ := eq_refl;
  ty_ren_TPi _ _ _ := eq_refl; tm_ren_lam _ _ := eq_refl;
  tm_ren_app _ _ _ := eq_refl;
  ty_subst_TPi _ _ _ := eq_refl; tm_subst_lam _ _ := eq_refl;
  tm_subst_app _ _ _ := eq_refl |}.
Canonical Structure pi.

#[export] Instance univ : UnivSyntax dim S.ty S.tm := {|
  TU := S.TU; TEl := S.TEl; cU := S.cU; clift := S.clift;
  ty_dsubst_TU _ _ := eq_refl; ty_dsubst_TEl _ _ := eq_refl;
  tm_dsubst_cU _ _ _ := eq_refl; tm_dsubst_clift _ _ := eq_refl;
  ty_ren_TU _ _ := eq_refl; ty_ren_TEl _ _ := eq_refl;
  tm_ren_cU _ _ _ := eq_refl; tm_ren_clift _ _ := eq_refl;
  ty_subst_TU _ _ := eq_refl; ty_subst_TEl _ _ := eq_refl;
  tm_subst_cU _ _ _ := eq_refl; tm_subst_clift _ _ := eq_refl |}.
Canonical Structure univ.

#[export] Instance boolCode : BoolCodeSyntax dim S.ty S.tm := {|
  cbool := S.cbool; tm_dsubst_cbool _ _ := eq_refl;
  tm_ren_cbool _ _ := eq_refl;
  tm_subst_cbool _ _ := eq_refl |}.
Canonical Structure boolCode.

#[export] Instance piCode : PiCodeSyntax dim S.ty S.tm := {|
  cpi := S.cpi; tm_dsubst_cpi _ _ _ := eq_refl;
  tm_ren_cpi _ _ _ := eq_refl;
  tm_subst_cpi _ _ _ := eq_refl |}.
Canonical Structure piCode.

End BoolPiU.
