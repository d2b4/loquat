(** What the stability proofs of C3 share: a combined induction over
    its five judgments, the action of the three substitutions on
    filling, on the right sides of the Kan equations of Π, Σ and path
    types and on that of the eliminator of the circle on a composition,
    and the substitution of dimension terms in a context of
    cofibrations (in one of types, in [ContextLaws.v]).

    Source: Written here, for the judgments of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, as [Typing.v] states them;
    filling is the paper's in §2.7, p. 442, and the Kan equations of Σ
    and Π types are the paper's in §2.8, p. 445, and §2.9, p. 446, and
    that of path types in §2.10, p. 447; the equation of the eliminator
    of the circle on a composition is the one that Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21), implement on the
    model's [fhcom], to which their Fig. 10 takes [hcom_S1], with their
    one family on [i = r ∨ φ] given as a tube and a base ([Typing.v]'s
    [s1ind_com]); C2's [Induction.v] (CartesianGlue),
    C1c's, with the laws of [s1ind_com] added. The
    laws of the Glue forms are in [ComGlueLaws.v].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Stability.
From Loquat.CartesianCircle Require Export Typing SubstLaws ContextLaws.
Import ListNotations.

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
  with wf_ty_mut := Induction for wf_ty Sort Prop
  with has_ty_mut := Induction for has_ty Sort Prop
  with ty_eq_mut := Induction for ty_eq Sort Prop
  with tm_eq_mut := Induction for tm_eq Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, has_ty_mut, ty_eq_mut,
  tm_eq_mut.

(** * Filling *)

Lemma tm_dsubst_fill sigma A r a t b :
  tm_dsubst (dup sigma) (fill A r a t b)
  = fill (ty_dsubst (dup sigma) A) (dsubst sigma r) (csubst sigma a)
      (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold fill; simpl.
  rewrite dsubst_up_shift, csubst_up_shift, tm_dsubst_up_shift.
  rewrite !ty_dsubst_comp, !tm_dsubst_comp.
  now rewrite (ty_dsubst_ext A _ _ (dup_shift_comp sigma)),
    (tm_dsubst_ext t _ _ (dup_shift_comp sigma)).
Qed.

Lemma tm_ren_fill xi A r a t b :
  tm_ren xi (fill A r a t b)
  = fill (ty_ren xi A) r a (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold fill, tm_dshift; simpl.
  now rewrite <- ?ty_dsubst_ren, <- ?tm_dsubst_ren.
Qed.

Lemma dlift_dup_shift tau n :
  tm_dsubst (dup dshift) (dlift tau n) = dlift (dlift tau) n.
Proof. unfold dlift; apply tm_dsubst_up_shift. Qed.

Lemma tm_subst_fill tau A r a t b :
  tm_subst (dlift tau) (fill A r a t b)
  = fill (ty_subst (dlift tau) A) r a (tm_subst (dlift tau) t)
      (tm_subst tau b).
Proof.
  unfold fill; simpl.
  rewrite tm_subst_dshift, !ty_dsubst_subst, !tm_dsubst_subst.
  now rewrite (ty_subst_ext _ _ _ (dlift_dup_shift tau)),
    (tm_subst_ext _ _ _ (dlift_dup_shift tau)).
Qed.

(** Filling to [s] is the [com] to [s] (§2.7, p. 442). *)
Lemma fill_dsubst1 A r a t b s :
  tm_dsubst1 s (fill A r a t b) = com A r s a t b.
Proof.
  unfold fill, tm_dsubst1, tm_dshift; cbn [tm_dsubst].
  rewrite !ty_dsubst_comp, !tm_dsubst_comp.
  rewrite (ty_dsubst_ext A _ dvar), (tm_dsubst_ext t _ dvar),
    (tm_dsubst_ext b _ dvar) by (intros [|n]; reflexivity).
  rewrite ty_dsubst_id, !tm_dsubst_id.
  rewrite (csubst1_shift s a : csubst (dscons s dvar) (cshift a) = a).
  now destruct r.
Qed.

(** * The Kan equation of Σ types *)

Lemma tm_dsubst_com_sigma sigma A B r r' a t b :
  tm_dsubst sigma (com_sigma A B r r' a t b)
  = com_sigma (ty_dsubst (dup sigma) A) (ty_dsubst (dup sigma) B)
      (dsubst sigma r) (dsubst sigma r') (csubst sigma a)
      (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold com_sigma; simpl.
  now rewrite ty_dsubst_subst1, tm_dsubst_fill.
Qed.

Lemma tm_ren_com_sigma xi A B r r' a t b :
  tm_ren xi (com_sigma A B r r' a t b)
  = com_sigma (ty_ren xi A) (ty_ren (up_ren xi) B) r r' a
      (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold com_sigma; simpl.
  now rewrite ty_ren_subst1, tm_ren_fill.
Qed.

Lemma tm_subst_com_sigma tau A B r r' a t b :
  tm_subst tau (com_sigma A B r r' a t b)
  = com_sigma (ty_subst (dlift tau) A) (ty_subst (up (dlift tau)) B)
      r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
Proof.
  unfold com_sigma; simpl.
  now rewrite ty_subst_subst1, tm_subst_fill.
Qed.

(** * The Kan equation of Π types *)

Lemma tm_dsubst_com_pi sigma A B r r' a t b :
  tm_dsubst sigma (com_pi A B r r' a t b)
  = com_pi (ty_dsubst (dup sigma) A) (ty_dsubst (dup sigma) B)
      (dsubst sigma r) (dsubst sigma r') (csubst sigma a)
      (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold com_pi, coe; cbn [tm_dsubst ty_dsubst].
  rewrite ty_dsubst_subst, tm_dsubst_fill, !tm_dsubst_ren, !ty_dsubst_ren.
  do 2 f_equal.
  apply ty_subst_ext; intros [|n]; cbn [scons]; [|reflexivity].
  now rewrite tm_dsubst_fill, ty_dsubst_ren.
Qed.

Lemma tm_ren_com_pi xi A B r r' a t b :
  tm_ren xi (com_pi A B r r' a t b)
  = com_pi (ty_ren xi A) (ty_ren (up_ren xi) B) r r' a
      (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold com_pi, coe; cbn [tm_ren ty_ren].
  rewrite ty_ren_subst, ty_subst_ren, tm_ren_fill, !tm_ren_comp,
    !ty_ren_up_shift.
  do 2 f_equal.
  apply ty_subst_ext; intros [|n]; cbn [scons up_ren tm_ren]; [|reflexivity].
  now rewrite tm_ren_fill, ty_ren_up_shift.
Qed.

Lemma tm_subst_com_pi tau A B r r' a t b :
  tm_subst tau (com_pi A B r r' a t b)
  = com_pi (ty_subst (dlift tau) A) (ty_subst (up (dlift tau)) B)
      r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
Proof.
  assert (E : forall n, dlift (up tau) (S n) = tm_ren S (dlift tau n))
    by (intros n; unfold dlift, up; simpl; symmetry; apply tm_ren_dshift).
  unfold com_pi, coe; cbn [tm_subst ty_subst].
  rewrite !ty_subst_comp, tm_subst_fill, !tm_subst_ren, !ty_subst_ren,
    !tm_ren_subst, !ty_ren_subst.
  do 2 f_equal.
  - apply ty_subst_ext; intros [|n]; cbn [scons up].
    + rewrite tm_subst_fill, ty_subst_ren; cbn [tm_subst scons up].
      now rewrite (ty_subst_ext A _ _ E).
    + cbn [tm_subst up scons].
      rewrite E, tm_subst_ren, <- (tm_subst_id (tm_ren S _)), tm_subst_ren.
      reflexivity.
  - now rewrite (tm_subst_ext t _ _ E), (ty_subst_ext A _ _ E).
  - now rewrite (ty_subst_ext A _ _ E).
Qed.

(** * The Kan equation of path types *)

Lemma tm_dsubst_com_path sigma A a0 a1 r r' a t b :
  tm_dsubst sigma (com_path A a0 a1 r r' a t b)
  = com_path (ty_dsubst (dup (dup sigma)) A) (tm_dsubst (dup sigma) a0)
      (tm_dsubst (dup sigma) a1) (dsubst sigma r) (dsubst sigma r')
      (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold com_path; simpl.
  rewrite !dsubst_up_shift, !csubst_up_shift, !tm_dsubst_up_shift.
  rewrite !ty_dsubst_comp, !tm_dsubst_comp.
  now rewrite (ty_dsubst_ext A _ _ (dswap_comp sigma)),
    !(tm_dsubst_ext _ _ _ (dins1_comp sigma)).
Qed.

Lemma tm_ren_com_path xi A a0 a1 r r' a t b :
  tm_ren xi (com_path A a0 a1 r r' a t b)
  = com_path (ty_ren xi A) (tm_ren xi a0) (tm_ren xi a1) r r' a
      (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold com_path, tm_dshift; simpl.
  now rewrite <- ?ty_dsubst_ren, <- ?tm_dsubst_ren.
Qed.

Lemma tm_subst_com_path tau A a0 a1 r r' a t b :
  tm_subst tau (com_path A a0 a1 r r' a t b)
  = com_path (ty_subst (dlift (dlift tau)) A) (tm_subst (dlift tau) a0)
      (tm_subst (dlift tau) a1) r r' a (tm_subst (dlift tau) t)
      (tm_subst tau b).
Proof.
  unfold com_path; simpl.
  rewrite tm_subst_dshift, !ty_dsubst_subst, !tm_dsubst_subst.
  assert (E1 : forall n, tm_dsubst dswap (dlift (dlift tau) n) = dlift (dlift tau) n)
    by (intros n; unfold dlift, tm_dshift; rewrite !tm_dsubst_comp;
        now apply tm_dsubst_ext).
  assert (E2 : forall n, tm_dsubst dins1 (dlift tau n) = dlift (dlift tau) n)
    by (intros n; unfold dlift, tm_dshift; rewrite !tm_dsubst_comp;
        now apply tm_dsubst_ext).
  now rewrite (ty_subst_ext _ _ _ E1), !(tm_subst_ext _ _ _ E2).
Qed.

(** * The equation of the eliminator of the circle on a composition *)

Lemma up_dlift tau n : up (dlift tau) n = dlift (up tau) n.
Proof. destruct n as [|n]; [reflexivity |]; unfold up, dlift; cbn; apply tm_ren_dshift. Qed.

Lemma tm_dsubst_s1ind_com sigma C b l r r' a t u :
  tm_dsubst sigma (s1ind_com C b l r r' a t u)
  = s1ind_com (ty_dsubst sigma C) (tm_dsubst sigma b) (tm_dsubst (dup sigma) l)
      (dsubst sigma r) (dsubst sigma r') (csubst sigma a)
      (tm_dsubst (dup sigma) t) (tm_dsubst sigma u).
Proof.
  unfold s1ind_com; cbn [tm_dsubst].
  rewrite ty_dsubst_subst1, tm_dsubst_fill, ty_dsubst_up_shift, tm_dsubst_up_shift.
  rewrite !tm_dsubst_comp, (tm_dsubst_ext l _ _ (dup_shift_comp sigma)).
  reflexivity.
Qed.

Lemma tm_ren_s1ind_com xi C b l r r' a t u :
  tm_ren xi (s1ind_com C b l r r' a t u)
  = s1ind_com (ty_ren (up_ren xi) C) (tm_ren xi b) (tm_ren xi l) r r' a
      (tm_ren xi t) (tm_ren xi u).
Proof.
  unfold s1ind_com; cbn [tm_ren].
  rewrite ty_ren_subst1, tm_ren_fill, ty_ren_dshift, tm_ren_dshift.
  now rewrite <- tm_dsubst_ren.
Qed.

Lemma tm_subst_s1ind_com tau C b l r r' a t u :
  tm_subst tau (s1ind_com C b l r r' a t u)
  = s1ind_com (ty_subst (up tau) C) (tm_subst tau b) (tm_subst (dlift tau) l) r r' a
      (tm_subst (dlift tau) t) (tm_subst tau u).
Proof.
  unfold s1ind_com; cbn [tm_subst].
  rewrite ty_subst_subst1, tm_subst_fill, tm_subst_dshift.
  rewrite (ty_subst_ext _ _ _ (up_dlift tau)), ty_subst_dshift.
  rewrite tm_dsubst_subst, (tm_subst_ext _ _ _ (dlift_dup_shift tau)).
  reflexivity.
Qed.
