(** The syntax of the feature pilot's product of booleans and Π with their
    codes in the universes, over C1a-Conj's interval: its types and terms,
    the substitution of dimension terms, the renaming of term variables and
    the substitution of terms, and its rows of the base and of each former's
    module type.

    Source: Written here, following C5's [Syntax.v] (CartesianTarget),
    whose constructors and clauses at these formers these are, and
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution, p. 436). Part (p4) of the reuse plan,
    version (ii): one module type per former.

    System: FeaturePilot_Modules. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Import Kan Bool Pi Univ BoolCode PiCode.
From Loquat.FeaturePilot_Modules Require Import Intervals.

Module BoolPiU.
Import C1aConj.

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

(** * Rows

    Each clause holds by computation. *)

Module BaseRow <: Base C1aConj.
  Definition ty := ty.
  Definition tm := tm.
  Definition var := var.
  Definition ty_dsubst := ty_dsubst.
  Definition tm_dsubst := tm_dsubst.
  Definition ty_ren := ty_ren.
  Definition tm_ren := tm_ren.
  Definition tm_dsubst_var sigma n := eq_refl (tm_dsubst sigma (var n)).
  Definition tm_ren_var xi n := eq_refl (tm_ren xi (var n)).
  Definition ty_subst := ty_subst.
  Definition tm_subst := tm_subst.
  Definition tm_subst_var tau n := eq_refl (tm_subst tau (var n)).
  Definition up := up.
  Definition dlift := dlift.
End BaseRow.

Module KanRow <: KanSyntax C1aConj BaseRow.
  Definition com := com.
  Definition abort := abort.
  Definition tsplit := tsplit.
  Definition tm_dsubst_com sigma A r r' a t b :=
    eq_refl (tm_dsubst sigma (com A r r' a t b)).
  Definition tm_dsubst_abort sigma := eq_refl (tm_dsubst sigma abort).
  Definition tm_dsubst_tsplit sigma a t b u :=
    eq_refl (tm_dsubst sigma (tsplit a t b u)).
  Definition tm_ren_com xi A r r' a t b := eq_refl (tm_ren xi (com A r r' a t b)).
  Definition tm_ren_abort xi := eq_refl (tm_ren xi abort).
  Definition tm_ren_tsplit xi a t b u := eq_refl (tm_ren xi (tsplit a t b u)).
  Definition tm_subst_com tau A r r' a t b :=
    eq_refl (tm_subst tau (com A r r' a t b)).
  Definition tm_subst_abort tau := eq_refl (tm_subst tau abort).
  Definition tm_subst_tsplit tau a t b u :=
    eq_refl (tm_subst tau (tsplit a t b u)).
End KanRow.

Module BoolRow <: BoolSyntax C1aConj BaseRow.
  Definition TBool := TBool.
  Definition ttrue := ttrue.
  Definition tfalse := tfalse.
  Definition tif := tif.
  Definition ty_dsubst_TBool sigma := eq_refl (ty_dsubst sigma TBool).
  Definition tm_dsubst_ttrue sigma := eq_refl (tm_dsubst sigma ttrue).
  Definition tm_dsubst_tfalse sigma := eq_refl (tm_dsubst sigma tfalse).
  Definition tm_dsubst_tif sigma C u v1 v2 :=
    eq_refl (tm_dsubst sigma (tif C u v1 v2)).
  Definition ty_ren_TBool xi := eq_refl (ty_ren xi TBool).
  Definition tm_ren_ttrue xi := eq_refl (tm_ren xi ttrue).
  Definition tm_ren_tfalse xi := eq_refl (tm_ren xi tfalse).
  Definition tm_ren_tif xi C u v1 v2 := eq_refl (tm_ren xi (tif C u v1 v2)).
  Definition ty_subst_TBool tau := eq_refl (ty_subst tau TBool).
  Definition tm_subst_ttrue tau := eq_refl (tm_subst tau ttrue).
  Definition tm_subst_tfalse tau := eq_refl (tm_subst tau tfalse).
  Definition tm_subst_tif tau C u v1 v2 :=
    eq_refl (tm_subst tau (tif C u v1 v2)).
End BoolRow.

Module PiRow <: PiSyntax C1aConj BaseRow.
  Definition TPi := TPi.
  Definition lam := lam.
  Definition app := app.
  Definition ty_dsubst_TPi sigma A B0 := eq_refl (ty_dsubst sigma (TPi A B0)).
  Definition tm_dsubst_lam sigma t := eq_refl (tm_dsubst sigma (lam t)).
  Definition tm_dsubst_app sigma t u := eq_refl (tm_dsubst sigma (app t u)).
  Definition ty_ren_TPi xi A B0 := eq_refl (ty_ren xi (TPi A B0)).
  Definition tm_ren_lam xi t := eq_refl (tm_ren xi (lam t)).
  Definition tm_ren_app xi t u := eq_refl (tm_ren xi (app t u)).
  Definition ty_subst_TPi tau A B0 := eq_refl (ty_subst tau (TPi A B0)).
  Definition tm_subst_lam tau t := eq_refl (tm_subst tau (lam t)).
  Definition tm_subst_app tau t u := eq_refl (tm_subst tau (app t u)).
End PiRow.

Module UnivRow <: UnivSyntax C1aConj BaseRow.
  Definition TU := TU.
  Definition TEl := TEl.
  Definition cU := cU.
  Definition clift := clift.
  Definition ty_dsubst_TU sigma l := eq_refl (ty_dsubst sigma (TU l)).
  Definition ty_dsubst_TEl sigma a := eq_refl (ty_dsubst sigma (TEl a)).
  Definition tm_dsubst_cU sigma l j := eq_refl (tm_dsubst sigma (cU l j)).
  Definition tm_dsubst_clift sigma a := eq_refl (tm_dsubst sigma (clift a)).
  Definition ty_ren_TU xi l := eq_refl (ty_ren xi (TU l)).
  Definition ty_ren_TEl xi a := eq_refl (ty_ren xi (TEl a)).
  Definition tm_ren_cU xi l j := eq_refl (tm_ren xi (cU l j)).
  Definition tm_ren_clift xi a := eq_refl (tm_ren xi (clift a)).
  Definition ty_subst_TU tau l := eq_refl (ty_subst tau (TU l)).
  Definition ty_subst_TEl tau a := eq_refl (ty_subst tau (TEl a)).
  Definition tm_subst_cU tau l j := eq_refl (tm_subst tau (cU l j)).
  Definition tm_subst_clift tau a := eq_refl (tm_subst tau (clift a)).
End UnivRow.

Module BoolCodeRow <: BoolCodeSyntax C1aConj BaseRow.
  Definition cbool := cbool.
  Definition tm_dsubst_cbool sigma l := eq_refl (tm_dsubst sigma (cbool l)).
  Definition tm_ren_cbool xi l := eq_refl (tm_ren xi (cbool l)).
  Definition tm_subst_cbool tau l := eq_refl (tm_subst tau (cbool l)).
End BoolCodeRow.

Module PiCodeRow <: PiCodeSyntax C1aConj BaseRow.
  Definition cpi := cpi.
  Definition tm_dsubst_cpi sigma a b := eq_refl (tm_dsubst sigma (cpi a b)).
  Definition tm_ren_cpi xi a b := eq_refl (tm_ren xi (cpi a b)).
  Definition tm_subst_cpi tau a b := eq_refl (tm_subst tau (cpi a b)).
End PiCodeRow.

End BoolPiU.
