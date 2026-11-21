(** Laws of the substitution of terms for term variables that the
    cubical rows derive from the laws their inductions prove, generic
    over the terms: a substitution by variables is a renaming, how the
    single substitutions of a term and of a dimension commute with
    renaming and substitution, and substitution under a binder. Each
    lemma takes the row's operations and laws as arguments, every one
    of them in the order of the section below, so that a row takes a
    lemma as [Definition x := gen x] with a notation [gen] that supplies
    them; the lemma then has the row's own statement, which rewrites
    the row's goals.

    Source: Written here, for the shared cubical library; the laws and
    their proofs are those of C1c's to C4's [SubstLaws.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), which follow the composition laws of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.6 (p. 441), in the
    σ-calculus form of Abadi, Cardelli, Curien and Lévy (Explicit
    Substitutions, JFP 1991, the authors' version of 31 May 1991), with
    the row's definitions unfolded by equations given as arguments. In
    that form the laws are of the substitutions defined by recursion on
    the syntax, which that calculus states as rules of its explicit
    substitutions: composition is its rule Clos, [a[s][t] = a[s ∘ t]]
    (§3.1, p. 11), with a renaming read as a substitution; the laws at a
    lifted or a single substitution are equations derived with the rules
    its §3.2 adds (pp. 17–18). That calculus has one sort of variables,
    so the laws relating the substitution of dimensions to that of terms
    have no counterpart there. [ty_subst1_shift] is C2's and C3's
    [GlueTyping.v]'s and C4's and C5's [IdentitySquare.v]'s, and
    [tm_subst1_shift] C4's and C5's [IdentitySquare.v]'s, in place of a
    local lemma of this file that stated it at [scons], both moved here
    on 2026-11-13.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section TermSubst.

  (** The row's syntax and operations. *)
  Variables (ty tm dim : Type) (var : nat -> tm) (dvar : nat -> dim)
    (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
    (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
    (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
    (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
    (scons : tm -> (nat -> tm) -> nat -> tm) (up dlift : (nat -> tm) -> nat -> tm)
    (ty_subst1 : tm -> ty -> ty) (tm_subst1 : tm -> tm -> tm)
    (ty_dshift : ty -> ty) (tm_dshift : tm -> tm)
    (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm).

  (** The row's definitions, which it proves by [eq_refl]. *)
  Hypotheses
    (scons_0 : forall u tau, scons u tau 0 = u)
    (scons_S : forall u tau n, scons u tau (S n) = tau n)
    (up_def : forall tau, up tau = scons (var 0) (fun n => tm_ren S (tau n)))
    (dlift_def : forall tau, dlift tau = fun n => tm_dshift (tau n))
    (ty_subst1_def : forall u C, ty_subst1 u C = ty_subst (scons u var) C)
    (tm_subst1_def : forall u t, tm_subst1 u t = tm_subst (scons u var) t)
    (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
    (tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t)
    (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
    (tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t)
    (tm_ren_var : forall xi n, tm_ren xi (var n) = var (xi n))
    (tm_subst_var : forall tau n, tm_subst tau (var n) = tau n)
    (tm_dsubst_var : forall sigma n, tm_dsubst sigma (var n) = var n).

  (** The laws the row's inductions prove. *)
  Hypotheses
    (ty_subst_ext : forall A tau rho,
      (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A)
    (tm_subst_ext : forall t tau rho,
      (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t)
    (ty_subst_ren : forall A tau xi,
      ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A)
    (tm_subst_ren : forall t tau xi,
      tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t)
    (ty_ren_subst : forall A xi tau,
      ty_ren xi (ty_subst tau A) = ty_subst (fun n => tm_ren xi (tau n)) A)
    (tm_ren_subst : forall t xi tau,
      tm_ren xi (tm_subst tau t) = tm_subst (fun n => tm_ren xi (tau n)) t)
    (ty_dsubst_subst : forall A sigma tau, ty_dsubst sigma (ty_subst tau A)
      = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A))
    (tm_dsubst_subst : forall t sigma tau, tm_dsubst sigma (tm_subst tau t)
      = tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t))
    (ty_subst_id : forall A, ty_subst var A = A)
    (tm_subst_id : forall t, tm_subst var t = t)
    (ty_subst_comp : forall A tau rho, ty_subst tau (ty_subst rho A)
      = ty_subst (fun n => tm_subst tau (rho n)) A)
    (tm_subst_comp : forall t tau rho, tm_subst tau (tm_subst rho t)
      = tm_subst (fun n => tm_subst tau (rho n)) t)
    (tm_ren_ext : forall t xi zeta,
      (forall n, xi n = zeta n) -> tm_ren xi t = tm_ren zeta t)
    (tm_ren_comp : forall t xi zeta,
      tm_ren xi (tm_ren zeta t) = tm_ren (fun n => xi (zeta n)) t)
    (tm_dsubst1_shift : forall r t, tm_dsubst1 r (tm_dshift t) = t).

  (** The row's computations at variables and at [scons]. *)
  Local Ltac norm :=
    repeat progress rewrite ?scons_0, ?scons_S, ?tm_ren_var, ?tm_subst_var,
      ?tm_dsubst_var.

  (** A substitution of variables is the renaming it substitutes by. *)
  Lemma ty_subst_var_ren xi A : ty_subst (fun k => var (xi k)) A = ty_ren xi A.
  Proof.
    rewrite <- (ty_subst_id (ty_ren xi A)), ty_subst_ren; reflexivity.
  Qed.

  Lemma tm_subst_var_ren xi t : tm_subst (fun k => var (xi k)) t = tm_ren xi t.
  Proof.
    rewrite <- (tm_subst_id (tm_ren xi t)), tm_subst_ren; reflexivity.
  Qed.

  (** * Single substitutions *)

  (** A term weakened past a variable, at any term: a substitution that
      is the identity but at variable 0, after the shift. *)
  Lemma tm_subst1_shift u t : tm_subst1 u (tm_ren S t) = t.
  Proof.
    rewrite tm_subst1_def, tm_subst_ren; transitivity (tm_subst var t);
      [apply tm_subst_ext; intros; apply scons_S | apply tm_subst_id].
  Qed.

  Lemma ty_ren_subst1 xi u C :
    ty_ren xi (ty_subst1 u C) = ty_subst1 (tm_ren xi u) (ty_ren (up_ren xi) C).
  Proof.
    rewrite !ty_subst1_def, ty_ren_subst, ty_subst_ren.
    apply ty_subst_ext; intros [|n]; cbn; norm; reflexivity.
  Qed.

  Lemma ty_dsubst_subst1 sigma u C :
    ty_dsubst sigma (ty_subst1 u C)
    = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
  Proof.
    rewrite !ty_subst1_def, ty_dsubst_subst; apply ty_subst_ext.
    intros [|n]; norm; reflexivity.
  Qed.

  Lemma ty_subst_subst1 tau u C :
    ty_subst tau (ty_subst1 u C) = ty_subst1 (tm_subst tau u) (ty_subst (up tau) C).
  Proof.
    rewrite !ty_subst1_def, !ty_subst_comp; apply ty_subst_ext.
    intros [|n]; rewrite up_def; norm; [reflexivity|].
    symmetry; rewrite <- tm_subst1_def; apply tm_subst1_shift.
  Qed.

  Lemma tm_ren_subst1 xi u t :
    tm_ren xi (tm_subst1 u t) = tm_subst1 (tm_ren xi u) (tm_ren (up_ren xi) t).
  Proof.
    rewrite !tm_subst1_def, tm_ren_subst, tm_subst_ren.
    apply tm_subst_ext; intros [|n]; cbn; norm; reflexivity.
  Qed.

  Lemma tm_dsubst_subst1 sigma u t :
    tm_dsubst sigma (tm_subst1 u t)
    = tm_subst1 (tm_dsubst sigma u) (tm_dsubst sigma t).
  Proof.
    rewrite !tm_subst1_def, tm_dsubst_subst; apply tm_subst_ext.
    intros [|n]; norm; reflexivity.
  Qed.

  Lemma tm_subst_subst1 tau u t :
    tm_subst tau (tm_subst1 u t) = tm_subst1 (tm_subst tau u) (tm_subst (up tau) t).
  Proof.
    rewrite !tm_subst1_def, !tm_subst_comp; apply tm_subst_ext.
    intros [|n]; rewrite up_def; norm; [reflexivity|].
    symmetry; rewrite <- tm_subst1_def; apply tm_subst1_shift.
  Qed.

  Lemma ty_subst_dshift tau A :
    ty_subst (dlift tau) (ty_dshift A) = ty_dshift (ty_subst tau A).
  Proof.
    rewrite !ty_dshift_def, ty_dsubst_subst, dlift_def; apply ty_subst_ext.
    intros; now rewrite tm_dshift_def.
  Qed.

  Lemma tm_subst_dshift tau t :
    tm_subst (dlift tau) (tm_dshift t) = tm_dshift (tm_subst tau t).
  Proof.
    rewrite !tm_dshift_def, tm_dsubst_subst, dlift_def; apply tm_subst_ext.
    intros; now rewrite tm_dshift_def.
  Qed.

  Lemma dlift_dsubst1 r tau n : tm_dsubst (dscons r dvar) (dlift tau n) = tau n.
  Proof. rewrite dlift_def, <- tm_dsubst1_def; apply tm_dsubst1_shift. Qed.

  Lemma ty_subst_dsubst1 tau r A :
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A).
  Proof.
    rewrite !ty_dsubst1_def, ty_dsubst_subst; apply ty_subst_ext.
    intros n; symmetry; apply dlift_dsubst1.
  Qed.

  Lemma tm_subst_dsubst1 tau r t :
    tm_subst tau (tm_dsubst1 r t) = tm_dsubst1 r (tm_subst (dlift tau) t).
  Proof.
    rewrite !tm_dsubst1_def, tm_dsubst_subst; apply tm_subst_ext.
    intros n; symmetry; apply dlift_dsubst1.
  Qed.

  (** Substitution under a binder of a term commutes with weakening. *)
  Lemma ty_subst_up_shift tau A :
    ty_subst (up tau) (ty_ren S A) = ty_ren S (ty_subst tau A).
  Proof.
    rewrite ty_subst_ren, ty_ren_subst, up_def; apply ty_subst_ext.
    intros; now rewrite scons_S.
  Qed.

  Lemma tm_subst_up_shift tau t :
    tm_subst (up tau) (tm_ren S t) = tm_ren S (tm_subst tau t).
  Proof.
    rewrite tm_subst_ren, tm_ren_subst, up_def; apply tm_subst_ext.
    intros; now rewrite scons_S.
  Qed.

  (** A substitution under a binder, then of one term for its variable. *)
  Lemma ty_subst1_up v sigma X :
    ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X.
  Proof.
    rewrite ty_subst1_def, ty_subst_comp; apply ty_subst_ext.
    intros [|n]; rewrite up_def; norm; [reflexivity|].
    rewrite <- tm_subst1_def; apply tm_subst1_shift.
  Qed.

  (** The same, the other variables shifted past the one substituted, as
      at the family of a Π type under its argument. *)
  Lemma ty_subst_scons_up_shift v sigma X :
    ty_subst (scons v (fun n => var (S n))) (ty_subst (up sigma) X) =
    ty_subst (scons v (fun n => tm_ren S (sigma n))) X.
  Proof.
    rewrite ty_subst_comp; apply ty_subst_ext.
    intros [|n]; rewrite up_def; norm; [reflexivity|].
    rewrite tm_subst_ren, <- (tm_subst_id (tm_ren S (sigma n))), tm_subst_ren.
    apply tm_subst_ext; intros; norm; reflexivity.
  Qed.

  Lemma tm_subst1_up v sigma t :
    tm_subst1 v (tm_subst (up sigma) t) = tm_subst (scons v sigma) t.
  Proof.
    rewrite tm_subst1_def, tm_subst_comp; apply tm_subst_ext.
    intros [|n]; rewrite up_def; norm; [reflexivity|].
    rewrite <- tm_subst1_def; apply tm_subst1_shift.
  Qed.

  (** The family of a Π type weakened past its domain, at its variable. *)
  Lemma ty_subst1_var0_shift B : ty_subst1 (var 0) (ty_ren (up_ren S) B) = B.
  Proof.
    rewrite ty_subst1_def, ty_subst_ren; transitivity (ty_subst var B);
      [apply ty_subst_ext; intros [|n]; cbn; norm; reflexivity | apply ty_subst_id].
  Qed.

  (** A type weakened past a variable, at any term. *)
  Lemma ty_subst1_shift v B : ty_subst1 v (ty_ren S B) = B.
  Proof.
    rewrite ty_subst1_def, ty_subst_ren; transitivity (ty_subst var B);
      [apply ty_subst_ext; intros n; norm; reflexivity | apply ty_subst_id].
  Qed.

  (** A renaming under the binder of a substitution's image. *)
  Lemma ty_ren_up_subst xi tau A :
    ty_ren (up_ren xi) (ty_subst (up tau) A)
    = ty_subst (up (fun n => tm_ren xi (tau n))) A.
  Proof.
    rewrite ty_ren_subst, !up_def; apply ty_subst_ext; intros [| n]; norm;
      [reflexivity |].
    rewrite !tm_ren_comp; now apply tm_ren_ext.
  Qed.

  Lemma tm_ren_up_subst xi tau t :
    tm_ren (up_ren xi) (tm_subst (up tau) t)
    = tm_subst (up (fun n => tm_ren xi (tau n))) t.
  Proof.
    rewrite tm_ren_subst, !up_def; apply tm_subst_ext; intros [| n]; norm;
      [reflexivity |].
    rewrite !tm_ren_comp; now apply tm_ren_ext.
  Qed.

End TermSubst.
