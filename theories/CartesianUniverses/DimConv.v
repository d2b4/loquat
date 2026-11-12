(** Equal dimensions in the judgments of C4: when the cofibrations
    entail [x = σ(x)] for every dimension variable [x], a well-formed
    type is judgmentally equal to its image under [σ], and a typed term
    to its image.

    Source: Written here, following C3's DimConv.v (CartesianCircle),
    with the rules of the universes, and through it Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.3 (dimension substitution,
    p. 436) and §2.4 (cofibrations, pp. 439–440), whose equality
    reflection (p. 439), with the congruence rules it gives for
    [r = r'] (p. 440), makes an entailed equation of dimensions an equality of
    the judgments that mention them; and Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, the observation before Remark
    4.18 (p. 23), that in [Γ, α] the substitution [ᾱp] is the identity
    up to judgmental equality, of which the theorem here is the
    analogue, and which the remark uses to recover a judgment under a
    restriction from its instances.

    The hypothesis on [σ] is C1a's [entails_unifier], whose laws are
    C1a's Unifiers.v. The right side of each equation need not be typed
    in the same context, since every rule of judgmental equality types
    only its left side, so the context is not substituted.

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianUniverses Require Export Induction.
From Loquat.CartesianInterval Require Export Unifiers.
Import ListNotations.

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
  - (* W_bool *) apply TE_refl, W_bool; assumption.
  - (* W_pi *) apply TE_pi; auto.
  - (* W_sigma *) apply TE_sigma; auto.
  - (* W_path *) apply TE_path; [apply H, unifier_shift | apply H0 | apply H1]; auto.
  - (* W_glue *)
    match goal with Hu : entails_unifier _ _ |- _ =>
      destruct (entails_csubst_conv phi sigma a Hu) as [Ha1 Ha2] end.
    apply TE_glue; auto using W_glue, unifier_cons.
  - (* W_s1 *) apply TE_refl, W_s1; assumption.
  - (* W_U *) apply TE_refl, W_U; assumption.
  - (* W_El *) eapply TE_El; apply H; assumption.
  - (* T_var *) apply Typing.E_refl, T_var; assumption.
  - (* T_true *) apply Typing.E_refl, T_true; assumption.
  - (* T_false *) apply Typing.E_refl, T_false; assumption.
  - (* T_if *) apply E_if; auto.
  - (* T_lam *) apply E_lam; auto.
  - (* T_app *) eapply E_app; [apply H | apply H0]; auto.
  - (* T_pair *) apply E_pair; auto.
  - (* T_fst *) eapply E_fst; apply H; auto.
  - (* T_snd *) eapply E_snd; apply H; auto.
  - (* T_plam *) apply E_plam; [apply T_plam; auto | apply H0, unifier_shift; auto].
  - (* T_papp *) eapply E_papp; [apply H; auto | apply Hd; auto].
  - (* T_com *)
    destruct (entails_csubst_conv phi sigma a H3) as [Ha1 Ha2].
    apply E_com; auto using T_com, unifier_shift, unifier_cons.
  - (* T_glue *)
    match goal with Hu : entails_unifier _ _ |- _ =>
      destruct (entails_csubst_conv phi sigma a Hu) as [Ha1 Ha2] end.
    apply E_glue; auto using T_glue, unifier_cons.
  - (* T_unglue *)
    match goal with Hu : entails_unifier _ _ |- _ =>
      destruct (entails_csubst_conv phi sigma a Hu) as [Ha1 Ha2] end.
    eapply E_unglue; eauto using unifier_cons.
  - (* T_base *) apply Typing.E_refl, T_base; assumption.
  - (* T_loop *) apply E_loop; auto.
  - (* T_s1ind *)
    apply E_s1ind; auto using T_s1ind, unifier_shift.
  - (* T_abort *) apply Typing.E_refl, T_abort; assumption.
  - (* T_split *)
    destruct (entails_csubst_conv phi sigma a H3) as [Ha1 Ha2],
      (entails_csubst_conv phi sigma b H3) as [Hb1 Hb2].
    apply E_split; auto using T_split, unifier_cons.
  - (* T_conv *) apply E_conv with A; auto.
  - (* T_cU *) apply Typing.E_refl, T_cU; assumption.
  - (* T_cbool *) apply Typing.E_refl, T_cbool; assumption.
  - (* T_cs1 *) apply Typing.E_refl, T_cs1; assumption.
  - (* T_cpi *) apply E_cpi; auto.
  - (* T_csigma *) apply E_csigma; auto.
  - (* T_cpath *)
    apply E_cpath; [apply H, unifier_shift | apply H0 | apply H1]; auto.
  - (* T_cglue *)
    match goal with Hu : entails_unifier _ _ |- _ =>
      destruct (entails_csubst_conv phi sigma c Hu) as [Hc1 Hc2] end.
    apply E_cglue; auto using T_cglue, unifier_cons.
  - (* T_clift *) apply E_clift; auto.
Qed.

Corollary ty_eq_dsubst_conv phi Gamma A sigma :
  wf_ty phi Gamma A -> entails_unifier phi sigma ->
  ty_eq phi Gamma A (ty_dsubst sigma A).
Proof. intros; now apply judg_dsubst_conv. Qed.

Corollary tm_eq_dsubst_conv phi Gamma t A sigma :
  has_ty phi Gamma t A -> entails_unifier phi sigma ->
  tm_eq phi Gamma t (tm_dsubst sigma t) A.
Proof. intros; now apply judg_dsubst_conv. Qed.
