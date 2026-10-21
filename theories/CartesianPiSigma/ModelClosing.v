(** Closing a type or a term of C1c by a valuation of its dimension
    variables in [{0, 1}] and a substitution of terms for its term
    variables, and closing under a binder of a dimension, with the laws
    of closing under substitution, renaming and dimension shifts that
    the semantic judgments of [ModelValid.v] and the fundamental lemma
    use.

    Source: Written here, as the closing at which Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §4, Definition 4.1
    (p. 16), interprets a judgment; here at the points 0 and 1 only,
    with C1a's [Valuations.v] for the valuations.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.SubstLaws, CartesianInterval.Valuations.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Valuations.
From Loquat.CartesianPiSigma Require Import SubstLaws.

(** * Closing *)

Definition ty_cl (rho : nat -> bool) (sigma : nat -> tm) (A : ty) : ty :=
  ty_subst sigma (ty_dsubst (dval rho) A).

Definition tm_cl (rho : nat -> bool) (sigma : nat -> tm) (t : tm) : tm :=
  tm_subst sigma (tm_dsubst (dval rho) t).

(** Closing under a binder of a dimension: a line. *)
Definition ln_cl (rho : nat -> bool) (sigma : nat -> tm) (A : ty) : ty :=
  ty_subst (dlift sigma) (ty_dsubst (dup (dval rho)) A).

Definition lt_cl (rho : nat -> bool) (sigma : nat -> tm) (t : tm) : tm :=
  tm_subst (dlift sigma) (tm_dsubst (dup (dval rho)) t).

Lemma ln_cl_inst z rho sigma A :
  ty_dsubst1 (bdim z) (ln_cl rho sigma A) = ty_cl (bcons z rho) sigma A.
Proof.
  unfold ln_cl, ty_cl; rewrite <- ty_subst_dsubst1; f_equal.
  unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext, dval_bcons.
Qed.

Lemma lt_cl_inst z rho sigma t :
  tm_dsubst1 (bdim z) (lt_cl rho sigma t) = tm_cl (bcons z rho) sigma t.
Proof.
  unfold lt_cl, tm_cl; rewrite <- tm_subst_dsubst1; f_equal.
  unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext, dval_bcons.
Qed.

Lemma ty_cl_dsubst1 rho sigma r A :
  ty_cl rho sigma (ty_dsubst1 r A) = ty_cl (bcons (deval rho r) rho) sigma A.
Proof.
  unfold ty_cl; rewrite ty_dsubst_dsubst1, ty_subst_dsubst1, dsubst_dval.
  apply ln_cl_inst.
Qed.

Lemma tm_cl_dsubst1 rho sigma r t :
  tm_cl rho sigma (tm_dsubst1 r t) = tm_cl (bcons (deval rho r) rho) sigma t.
Proof.
  unfold tm_cl; rewrite tm_dsubst_dsubst1, tm_subst_dsubst1, dsubst_dval.
  apply lt_cl_inst.
Qed.

Lemma ty_cl_dshift z rho sigma A :
  ty_cl (bcons z rho) sigma (ty_dshift A) = ty_cl rho sigma A.
Proof. unfold ty_cl, ty_dshift; now rewrite ty_dsubst_comp. Qed.

Lemma ty_cl_subst1 rho sigma u B :
  ty_cl rho sigma (ty_subst1 u B)
  = ty_cl rho (scons (tm_cl rho sigma u) sigma) B.
Proof.
  unfold ty_cl, tm_cl; rewrite ty_dsubst_subst1; unfold ty_subst1.
  rewrite ty_subst_comp; apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_subst1_up v sigma X :
  ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X.
Proof.
  unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [|n]; [reflexivity |].
  unfold up; cbn; rewrite tm_subst_ren; apply tm_subst_id.
Qed.

Lemma tm_subst1_up v sigma t :
  tm_subst1 v (tm_subst (up sigma) t) = tm_subst (scons v sigma) t.
Proof.
  unfold tm_subst1; rewrite tm_subst_comp; apply tm_subst_ext; intros [|n]; [reflexivity |].
  unfold up; cbn; rewrite tm_subst_ren; apply tm_subst_id.
Qed.

Lemma tm_cl_subst1 rho sigma u t :
  tm_cl rho sigma (tm_subst1 u t)
  = tm_cl rho (scons (tm_cl rho sigma u) sigma) t.
Proof.
  unfold tm_cl; rewrite tm_dsubst_subst1; unfold tm_subst1.
  rewrite tm_subst_comp; apply tm_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma tm_cl_ren_S rho sigma t :
  tm_cl rho sigma (tm_ren S t) = tm_cl rho (fun n => sigma (S n)) t.
Proof. unfold tm_cl; rewrite tm_dsubst_ren, tm_subst_ren; reflexivity. Qed.

Lemma ty_cl_ren_S rho sigma A :
  ty_cl rho sigma (ty_ren S A) = ty_cl rho (fun n => sigma (S n)) A.
Proof.
  unfold ty_cl; rewrite ty_dsubst_ren, ty_subst_ren; reflexivity.
Qed.
