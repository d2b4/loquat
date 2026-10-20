(** Equal dimensions in the judgments of C1b: when the cofibrations
    entail [x = σ(x)] for every dimension variable [x], a well-formed
    type is judgmentally equal to its image under [σ], and a typed term
    to its image.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension substitution, p. 436) and §2.5
    (judgmental equality, pp. 440–441), whose equality reflection makes
    an entailed equation of dimensions an equality of the judgments
    that mention them; and Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Remark 4.18 (p. 23), which uses such a lemma to
    recover a judgment under a restriction from its instances.

    The hypothesis on [σ] is C1a's [entails_unifier]. The right side of
    each equation need not be typed in the same context, since every
    rule of judgmental equality types only its left side, so the
    context is not substituted. Entailment of a cofibration and of its
    image is transported through C1a's completeness for the cube model.

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.Induction, CartesianInterval.Decision,
    CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Unify.
From Loquat.CartesianPaths Require Export Induction.
Import ListNotations.

(** * Cofibrations *)

(** A substitution satisfying [entails_unifier φ σ] fixes, up to [φ],
    every valuation that satisfies [φ]. *)
Lemma unifier_sat phi sigma tau :
  entails_unifier phi sigma -> (forall c, In c phi -> sat tau c) ->
  forall n, dsubst tau (sigma n) = tau n.
Proof.
  intros H Htau n; symmetry; exact (entails_sound _ _ (H n) tau Htau).
Qed.

Lemma entails_csubst_conv phi sigma a :
  entails_unifier phi sigma ->
  entails (a :: phi) (csubst sigma a) /\ entails (csubst sigma a :: phi) a.
Proof.
  intros H; split; apply entails_complete; intros tau Htau.
  - rewrite sat_csubst; apply (sat_ext tau).
    + intros n; symmetry; apply (unifier_sat phi); auto using in_cons.
    + apply Htau; now left.
  - specialize (Htau (csubst sigma a) (or_introl eq_refl)) as Ha.
    rewrite sat_csubst in Ha; apply (sat_ext _ tau) in Ha; [exact Ha |].
    intros n; apply (unifier_sat phi); auto using in_cons.
Qed.

Lemma unifier_cons phi sigma a :
  entails_unifier phi sigma -> entails_unifier (a :: phi) sigma.
Proof.
  intros H n; apply (entails_weaken _ _ (H n)); auto using incl_tl, incl_refl.
Qed.

Lemma unifier_shift phi sigma :
  entails_unifier phi sigma -> entails_unifier (cshift_ctx phi) (dup sigma).
Proof.
  intros H [| n]; [apply Entailment.E_refl |].
  exact (entails_subst _ _ (H n) dshift).
Qed.

(** * Judgments *)

Theorem judg_dsubst_conv :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall sigma,
     entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
     entails_unifier phi sigma -> tm_eq phi Gamma t (tm_dsubst sigma t) A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  assert (Hd : forall phi sigma r, entails_unifier phi sigma ->
                 entails phi (ceq r (dsubst sigma r)))
    by (intros; now apply entails_unifier_dim).
  apply judg_mut; intros; try exact I; simpl.
  - apply TE_refl, W_bool; assumption.
  - apply TE_path; [apply H, unifier_shift | apply H0 | apply H1]; auto.
  - apply E_refl, T_var; assumption.
  - apply E_refl, T_true; assumption.
  - apply E_refl, T_false; assumption.
  - apply E_if; auto.
  - apply E_plam; [apply T_plam; auto | apply H, unifier_shift; auto].
  - eapply E_papp; [apply H; auto | apply Hd; auto].
  - destruct (entails_csubst_conv phi sigma a H3) as [Ha1 Ha2].
    apply E_com; auto using T_com, unifier_shift, unifier_cons.
  - apply E_refl, T_abort; assumption.
  - destruct (entails_csubst_conv phi sigma a H3) as [Ha1 Ha2],
      (entails_csubst_conv phi sigma b H3) as [Hb1 Hb2].
    apply E_split; auto using T_split, unifier_cons.
  - apply E_conv with A; auto.
Qed.

Corollary ty_eq_dsubst_conv phi Gamma A sigma :
  wf_ty phi Gamma A -> entails_unifier phi sigma ->
  ty_eq phi Gamma A (ty_dsubst sigma A).
Proof. intros; now apply judg_dsubst_conv. Qed.

Corollary tm_eq_dsubst_conv phi Gamma t A sigma :
  has_ty phi Gamma t A -> entails_unifier phi sigma ->
  tm_eq phi Gamma t (tm_dsubst sigma t) A.
Proof. intros; now apply judg_dsubst_conv. Qed.
