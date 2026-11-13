(** The interface of `ComGlueLaws.v`: the substitutions of a rung's
    syntax, their computation rules at the formers that `ComGlue.v`
    uses, and the laws the proofs of `ComGlueLaws.v` rewrite with, as
    the module type [LawsSyntax] over [GlueSyntax]. A rung's
    `RowLaws.v` gives its fields, each computation rule by [eq_refl].

    Source: Written here, as the module type of the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v` whole, with
    `ComGlue.v`"); the computation rules are the clauses of the
    rungs' substitutions, and the laws the rungs' lemmas of the same
    names.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.
From Loquat.LibCubical Require ComGlue.

(** The substitutions, their computation rules at the formers the
    definitions use, and the laws the proofs rewrite with. *)
Module Type LawsSyntax.
  Include Loquat.LibCubical.ComGlue.GlueSyntax.

  (** ** The substitutions *)
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline up dlift : (nat -> tm) -> nat -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.

  (** ** Computation rules *)
  Parameter Inline hcom_def : forall A r r' a t b,
    hcom A r r' a t b = com (ty_dshift A) r r' a t b.
  Parameter Inline dsubst_d0 : forall sigma, dsubst sigma d0 = d0.
  Parameter Inline dsubst_d1 : forall sigma, dsubst sigma d1 = d1.
  Parameter Inline dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n.
  Parameter Inline dup_0 : forall sigma, dup sigma 0 = dvar 0.
  Parameter Inline csubst_ceq : forall sigma r s,
    csubst sigma (ceq r s) = ceq (dsubst sigma r) (dsubst sigma s).
  Parameter Inline csubst_cor : forall sigma a b,
    csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b).
  Parameter Inline csubst_call : forall sigma a,
    csubst sigma (call a) = call (csubst (dup sigma) a).
  Parameter Inline up_0 : forall tau, up tau 0 = var 0.
  Parameter Inline up_S : forall tau n, up tau (S n) = tm_ren S (tau n).

  Parameter Inline ty_dsubst_TSigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_dsubst_TPi : forall sigma A B,
    ty_dsubst sigma (TPi A B) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_dsubst_TPath : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1).
  Parameter Inline tm_dsubst_var : forall sigma n, tm_dsubst sigma (var n) = var n.
  Parameter Inline tm_dsubst_app : forall sigma t u,
    tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u).
  Parameter Inline tm_dsubst_pair : forall sigma t u,
    tm_dsubst sigma (pair t u) = pair (tm_dsubst sigma t) (tm_dsubst sigma u).
  Parameter Inline tm_dsubst_fst : forall sigma t,
    tm_dsubst sigma (fst t) = fst (tm_dsubst sigma t).
  Parameter Inline tm_dsubst_snd : forall sigma t,
    tm_dsubst sigma (snd t) = snd (tm_dsubst sigma t).
  Parameter Inline tm_dsubst_plam : forall sigma t,
    tm_dsubst sigma (plam t) = plam (tm_dsubst (dup sigma) t).
  Parameter Inline tm_dsubst_papp : forall sigma t r,
    tm_dsubst sigma (papp t r) = papp (tm_dsubst sigma t) (dsubst sigma r).
  Parameter Inline tm_dsubst_com : forall sigma A r r' a t b,
    tm_dsubst sigma (com A r r' a t b)
    = com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
        (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
  Parameter Inline tm_dsubst_tsplit : forall sigma a t b u,
    tm_dsubst sigma (tsplit a t b u)
    = tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b)
        (tm_dsubst sigma u).
  Parameter Inline tm_dsubst_glue : forall sigma a t b,
    tm_dsubst sigma (glue a t b)
    = glue (csubst sigma a) (tm_dsubst sigma t) (tm_dsubst sigma b).
  Parameter Inline tm_dsubst_unglue : forall sigma a f g,
    tm_dsubst sigma (unglue a f g)
    = unglue (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g).

  Parameter Inline ty_ren_TSigma : forall xi A B,
    ty_ren xi (TSigma A B) = TSigma (ty_ren xi A) (ty_ren (up_ren xi) B).
  Parameter Inline ty_ren_TPi : forall xi A B,
    ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B).
  Parameter Inline ty_ren_TPath : forall xi A a0 a1,
    ty_ren xi (TPath A a0 a1) = TPath (ty_ren xi A) (tm_ren xi a0) (tm_ren xi a1).
  Parameter Inline tm_ren_var : forall xi n, tm_ren xi (var n) = var (xi n).
  Parameter Inline tm_ren_app : forall xi t u,
    tm_ren xi (app t u) = app (tm_ren xi t) (tm_ren xi u).
  Parameter Inline tm_ren_pair : forall xi t u,
    tm_ren xi (pair t u) = pair (tm_ren xi t) (tm_ren xi u).
  Parameter Inline tm_ren_fst : forall xi t, tm_ren xi (fst t) = fst (tm_ren xi t).
  Parameter Inline tm_ren_snd : forall xi t, tm_ren xi (snd t) = snd (tm_ren xi t).
  Parameter Inline tm_ren_plam : forall xi t, tm_ren xi (plam t) = plam (tm_ren xi t).
  Parameter Inline tm_ren_papp : forall xi t r,
    tm_ren xi (papp t r) = papp (tm_ren xi t) r.
  Parameter Inline tm_ren_com : forall xi A r r' a t b,
    tm_ren xi (com A r r' a t b) = com (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b).
  Parameter Inline tm_ren_tsplit : forall xi a t b u,
    tm_ren xi (tsplit a t b u) = tsplit a (tm_ren xi t) b (tm_ren xi u).
  Parameter Inline tm_ren_glue : forall xi a t b,
    tm_ren xi (glue a t b) = glue a (tm_ren xi t) (tm_ren xi b).
  Parameter Inline tm_ren_unglue : forall xi a f g,
    tm_ren xi (unglue a f g) = unglue a (tm_ren xi f) (tm_ren xi g).

  Parameter Inline ty_subst_TSigma : forall tau A B,
    ty_subst tau (TSigma A B) = TSigma (ty_subst tau A) (ty_subst (up tau) B).
  Parameter Inline ty_subst_TPi : forall tau A B,
    ty_subst tau (TPi A B) = TPi (ty_subst tau A) (ty_subst (up tau) B).
  Parameter Inline ty_subst_TPath : forall tau A a0 a1,
    ty_subst tau (TPath A a0 a1)
    = TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1).
  Parameter Inline tm_subst_var : forall tau n, tm_subst tau (var n) = tau n.
  Parameter Inline tm_subst_app : forall tau t u,
    tm_subst tau (app t u) = app (tm_subst tau t) (tm_subst tau u).
  Parameter Inline tm_subst_pair : forall tau t u,
    tm_subst tau (pair t u) = pair (tm_subst tau t) (tm_subst tau u).
  Parameter Inline tm_subst_fst : forall tau t,
    tm_subst tau (fst t) = fst (tm_subst tau t).
  Parameter Inline tm_subst_snd : forall tau t,
    tm_subst tau (snd t) = snd (tm_subst tau t).
  Parameter Inline tm_subst_plam : forall tau t,
    tm_subst tau (plam t) = plam (tm_subst (dlift tau) t).
  Parameter Inline tm_subst_papp : forall tau t r,
    tm_subst tau (papp t r) = papp (tm_subst tau t) r.
  Parameter Inline tm_subst_com : forall tau A r r' a t b,
    tm_subst tau (com A r r' a t b)
    = com (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
  Parameter Inline tm_subst_tsplit : forall tau a t b u,
    tm_subst tau (tsplit a t b u) = tsplit a (tm_subst tau t) b (tm_subst tau u).
  Parameter Inline tm_subst_glue : forall tau a t b,
    tm_subst tau (glue a t b) = glue a (tm_subst tau t) (tm_subst tau b).
  Parameter Inline tm_subst_unglue : forall tau a f g,
    tm_subst tau (unglue a f g) = unglue a (tm_subst tau f) (tm_subst tau g).

  (** ** Laws *)
  Parameter Inline tm_ren_comp : forall t xi zeta,
    tm_ren xi (tm_ren zeta t) = tm_ren (fun n => xi (zeta n)) t.
  Parameter Inline ty_ren_dshift : forall xi A,
    ty_ren xi (ty_dshift A) = ty_dshift (ty_ren xi A).
  Parameter Inline tm_ren_dshift : forall xi t,
    tm_ren xi (tm_dshift t) = tm_dshift (tm_ren xi t).
  Parameter Inline ty_ren_up_shift : forall xi C,
    ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C).
  Parameter Inline ty_dsubst_ren : forall A sigma xi,
    ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A).
  Parameter Inline tm_dsubst_ren : forall t sigma xi,
    tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t).
  Parameter Inline ty_dsubst_up_shift : forall sigma A,
    ty_dsubst (dup sigma) (ty_dshift A) = ty_dshift (ty_dsubst sigma A).
  Parameter Inline tm_dsubst_up_shift : forall sigma t,
    tm_dsubst (dup sigma) (tm_dshift t) = tm_dshift (tm_dsubst sigma t).
  Parameter Inline csubst_up_shift : forall sigma a,
    csubst (dup sigma) (cshift a) = cshift (csubst sigma a).
  Parameter Inline ty_subst_dshift : forall tau A,
    ty_subst (dlift tau) (ty_dshift A) = ty_dshift (ty_subst tau A).
  Parameter Inline tm_subst_dshift : forall tau t,
    tm_subst (dlift tau) (tm_dshift t) = tm_dshift (tm_subst tau t).
  Parameter Inline ty_subst_up_shift : forall tau A,
    ty_subst (up tau) (ty_ren S A) = ty_ren S (ty_subst tau A).
  Parameter Inline tm_subst_up_shift : forall tau t,
    tm_subst (up tau) (tm_ren S t) = tm_ren S (tm_subst tau t).
  Parameter Inline csubst_csubst1 : forall sigma r a,
    csubst sigma (csubst1 r a) = csubst1 (dsubst sigma r) (csubst (dup sigma) a).
  Parameter Inline ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Parameter Inline tm_dsubst_dsubst1 : forall sigma r t,
    tm_dsubst sigma (tm_dsubst1 r t) = tm_dsubst1 (dsubst sigma r) (tm_dsubst (dup sigma) t).
  Parameter Inline ty_ren_dsubst1 : forall xi r A,
    ty_ren xi (ty_dsubst1 r A) = ty_dsubst1 r (ty_ren xi A).
  Parameter Inline tm_ren_dsubst1 : forall xi r t,
    tm_ren xi (tm_dsubst1 r t) = tm_dsubst1 r (tm_ren xi t).
  Parameter Inline ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A).
  Parameter Inline tm_subst_dsubst1 : forall tau r t,
    tm_subst tau (tm_dsubst1 r t) = tm_dsubst1 r (tm_subst (dlift tau) t).
  Parameter Inline tm_dsubst_fill : forall sigma A r a t b,
    tm_dsubst (dup sigma) (fill A r a t b)
    = fill (ty_dsubst (dup sigma) A) (dsubst sigma r) (csubst sigma a)
        (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
  Parameter Inline tm_ren_fill : forall xi A r a t b,
    tm_ren xi (fill A r a t b) = fill (ty_ren xi A) r a (tm_ren xi t) (tm_ren xi b).
  Parameter Inline tm_subst_fill : forall tau A r a t b,
    tm_subst (dlift tau) (fill A r a t b)
    = fill (ty_subst (dlift tau) A) r a (tm_subst (dlift tau) t) (tm_subst tau b).
End LawsSyntax.
