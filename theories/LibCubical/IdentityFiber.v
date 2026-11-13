(** The homotopy fiber of the identity of any type, [fibX], and its
    laws under the substitutions, with the laws of the identity
    equivalence's types, over any rung's syntax. A module type
    [FiberSyntax], the names and laws the proofs use beyond
    [IdentitySyntax], and a functor [Make] over it and the rung's own
    [Equivalences], [ComGlue], [ComGlueLaws] and [IdentityEquiv]
    modules; a rung's `RowLaws.v` gives the fields, and its
    `IdentityFiber.v` includes [Make] at that row. The rows of
    `IdentityTypingRow.v` and `IdentityEquivTypingRow.v` take the
    results.

    Each proof is the rungs' own, but where a rung's proof computes a
    substitution with [cbn] or by conversion, here it rewrites with the
    module type's computation rules, and [is_equiv_id_eq] rewrites with
    [ty_subst_is_equiv] in place of unfolding [is_equiv].

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); the definitions and lemmas of C4's and
    C5's [IdentitySquare.v] (CartesianUniverses, CartesianTarget),
    moved here on 2026-11-13; the module type and functor follow the
    reuse pilot (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v`
    whole, with `ComGlue.v`").

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.
From Loquat.LibCubical Require Equivalences ComGlue ComGlueLaws IdentityEquiv.

(** The names and laws beyond [IdentitySyntax]: the single
    substitutions of a term and a dimension with their definitions, and
    the laws of a single substitution after a weakening. *)
Module Type FiberSyntax.
  Include Loquat.LibCubical.IdentityEquiv.IdentitySyntax.

  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline scons : tm -> (nat -> tm) -> nat -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline tm_subst1 : tm -> tm -> tm.

  Parameter Inline dscons_0 : forall r rho, dscons r rho 0 = r.
  Parameter Inline scons_0 : forall u tau, scons u tau 0 = u.
  Parameter Inline ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A.
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t.
  Parameter Inline ty_subst1_def : forall u C, ty_subst1 u C = ty_subst (scons u var) C.
  Parameter Inline tm_subst1_def : forall u t, tm_subst1 u t = tm_subst (scons u var) t.

  Parameter Inline ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A.
  Parameter Inline ty_subst1_shift : forall u A, ty_subst1 u (ty_ren S A) = A.
  Parameter Inline tm_subst1_shift : forall u t, tm_subst1 u (tm_ren S t) = t.
End FiberSyntax.

(** The definitions and lemmas, at a row and the rung's own modules. *)
Module Make (Import R : FiberSyntax)
  (Import E : Loquat.LibCubical.Equivalences.EquivDefs R)
  (Import G : Loquat.LibCubical.ComGlue.GlueDefs R E)
  (Import L : Loquat.LibCubical.ComGlueLaws.LawsDefs R E G)
  (Import I : Loquat.LibCubical.IdentityEquiv.IdentityDefs R E G L).

(** * The homotopy fiber of the identity *)

Lemma tm_ren_id_fun xi : tm_ren xi id_fun = id_fun.
Proof. unfold id_fun; now rewrite tm_ren_lam, tm_ren_var. Qed.

(** The homotopy fiber of the identity of [A] over the point [b], term
    index 0, in [A :: Γ]. *)
Definition fibX (A : ty) : ty := hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0).

(** The homotopy fiber of the identity of [A] over [b], whose element
    has [A] for its first component's type. *)
Definition fiberTy (A : ty) (b : tm) : ty :=
  TSigma A (TPath (ty_dshift (ty_ren S A)) (app id_fun (var 0)) (tm_ren S b)).

Lemma fiberTy_subst1 u A b :
  ty_subst1 u (TPath (ty_dshift (ty_ren S A)) (app id_fun (var 0)) (tm_ren S b))
  = TPath (ty_dshift A) (app id_fun u) b.
Proof.
  rewrite ty_subst1_def, ty_subst_TPath, ty_subst_dshift, tm_subst_app, tm_subst_var, scons_0,
    <- ty_subst1_def, ty_subst1_shift.
  unfold id_fun; now rewrite tm_subst_lam, tm_subst_var, up_0, <- tm_subst1_def, tm_subst1_shift.
Qed.

Lemma fibX_ren A : ty_ren S (fibX A) = fiberTy (ty_ren S (ty_ren S A)) (var 1).
Proof.
  unfold fibX, fiberTy; rewrite ty_ren_hfiber, tm_ren_id_fun, tm_ren_var; unfold hfiber.
  now rewrite tm_ren_id_fun.
Qed.

Lemma fibX_dshift A :
  ty_dshift (ty_ren S (fibX A)) = fiberTy (ty_dshift (ty_ren S (ty_ren S A))) (var 1).
Proof.
  rewrite fibX_ren; unfold fiberTy.
  rewrite (ty_dshift_def (TSigma _ _)), ty_dsubst_TSigma, ty_dsubst_TPath, <- !ty_dshift_def,
    ty_dsubst_up_shift, tm_dsubst_app, !tm_dsubst_var, <- ty_dshift_def, ty_ren_dshift.
  unfold id_fun; now rewrite tm_dsubst_lam, !tm_ren_var, !tm_dsubst_var.
Qed.

(** The body of the contraction at an end [r] of its dimension [i]. *)
Lemma pair_sq_dsubst1 r A :
  tm_dsubst1 r (pair (sq_at (ty_dshift A) (dvar 0) d0)
    (plam (sq_at (ty_dshift (ty_dshift A)) (dvar 1) (dvar 0))))
  = pair (sq_at A r d0) (plam (sq_at (ty_dshift A) (dshift_dim r) (dvar 0))).
Proof.
  rewrite tm_dsubst1_def, tm_dsubst_pair, tm_dsubst_plam, !tm_dsubst_sq_at, ty_dsubst_up_shift,
    <- ty_dsubst1_def, ty_dsubst1_shift, !dsubst_dvar, dsubst_d0, dup_0, dup_S, dscons_0.
  reflexivity.
Qed.

Lemma hfiber_centre A :
  hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0) = fiberTy (ty_ren S A) (var 0).
Proof. unfold hfiber, fiberTy; now rewrite tm_ren_id_fun. Qed.

(** * Laws of the identity equivalence's types *)

(** The contraction's type is the family of [contractible] at the
    centre. *)
Lemma contraction_type_eq A :
  TPi (fibX A) (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))
  = ty_subst1 centre (TPi (ty_ren S (fibX A))
      (TPath (ty_dshift (ty_ren S (ty_ren S (fibX A)))) (var 1) (var 0))).
Proof.
  rewrite ty_subst1_def, ty_subst_TPi, ty_subst_TPath, ty_subst_dshift, ty_subst_up_shift,
    !tm_subst_var, up_0, up_S, scons_0, <- ty_subst1_def, ty_subst1_shift.
  unfold centre; now rewrite tm_ren_pair, tm_ren_plam, tm_ren_var.
Qed.

(** The type of the proof that the identity is an equivalence is the
    family of [equiv] at the identity. *)
Lemma is_equiv_id_eq A :
  is_equiv A A id_fun = ty_subst1 id_fun (is_equiv (ty_ren S A) (ty_ren S A) (var 0)).
Proof.
  now rewrite ty_subst1_def, ty_subst_is_equiv, tm_subst_var, scons_0, <- ty_subst1_def,
    ty_subst1_shift.
Qed.

Lemma ty_ren_pi2 T B :
  ty_ren S (ty_ren S (TPi T (ty_ren S B))) =
  TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))).
Proof. now rewrite !ty_ren_TPi, !ty_ren_up_shift. Qed.

Lemma equiv_snd_id A :
  ty_subst1 id_fun (TPi (ty_ren S A)
    (contractible (hfiber (ty_ren S (ty_ren S A)) (ty_ren S (ty_ren S A)) (var 1) (var 0))))
  = is_equiv A A id_fun.
Proof. rewrite is_equiv_id_eq; unfold is_equiv; now rewrite tm_ren_var. Qed.

End Make.
