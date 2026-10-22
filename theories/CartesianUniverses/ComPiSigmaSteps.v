(** The Kan equations of C4's Σ and Π types after one elimination,
    the steps by which the computability of [com] reaches its
    components: the premises of [com] under renaming of term variables;
    [com_pi] applied to a term [u] is a [com] in the family at the
    filler of the coercion of [u], with its premises; and the
    projections of [com_sigma] are its two [com]s.

    Source: Written here, following C3's ComPiSigmaSteps.v
    (CartesianCircle), and through it C2's (CartesianGlue) and C1c's
    (CartesianPiSigma), whose statements and proofs hold unchanged over
    C4's judgments, for the equations of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.8 (Σ, p. 445) and §2.9 (Π, p. 446), by their β
    rules.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.ComPiSigmaTyping,
    CartesianUniverses.Inversion, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export ComPiSigmaTyping.
From Loquat.CartesianUniverses Require Import Inversion.
Import ListNotations.

(** * Renaming *)

Theorem kan_ok_ren xi phi Gamma Delta A r r' a t b :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> kan_ok phi Gamma A r r' a t b ->
  kan_ok phi Delta (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b).
Proof.
  intros Hxi HD (HA & Ht & Hb & Htb).
  pose proof (ren_ok_dshift _ _ _ Hxi) as Hxi'; pose proof (wf_ctx_dshift _ _ HD) as HD'.
  repeat split.
  - exact (wf_ty_ren _ _ _ _ _ Hxi' HD' HA).
  - exact (has_ty_ren _ _ _ _ _ _ Hxi' (wf_ctx_cof_weaken _ _ _ HD') Ht).
  - rewrite <- ty_ren_dsubst1; exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hb).
  - rewrite <- ty_ren_dsubst1, <- tm_ren_dsubst1.
    exact (tm_eq_ren _ _ _ _ _ _ _ Hxi (wf_ctx_cof_weaken _ _ _ HD) Htb).
Qed.

(** * Π types: application *)

Theorem kan_ok_pi_app phi Gamma A B r r' a t b u :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  has_ty phi Gamma u (ty_dsubst1 r' A) ->
  kan_ok phi Gamma (ty_subst1 (fill A r' cbot abort u) B) r r' a
    (app t (fill A r' cbot abort u)) (app b (coe A r' r u)).
Proof.
  intros HG H Hu.
  destruct H as (HP & Ht & Hb & Htb); apply wf_pi_inv in HP as [HA HB].
  pose proof (kan_ok_coe _ _ _ r' r _ HA Hu) as HK.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ HK) as HF.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as HC.
  change (com A r' r cbot abort u) with (coe A r' r u) in HC.
  set (F := fill A r' cbot abort u) in *.
  unfold ty_dsubst1 in Hb, Htb; cbn [ty_dsubst] in Hb, Htb.
  unfold kan_ok; repeat split.
  - exact (wf_ty_subst1 _ _ _ _ _ (wf_ctx_dshift _ _ HG) HB HF).
  - eapply T_app; [exact Ht | apply has_ty_cof_weaken, HF].
  - rewrite ty_dsubst1_subst1; unfold F; rewrite fill_dsubst1.
    change (com A r' r cbot abort u) with (coe A r' r u).
    eapply T_app; [exact Hb | exact HC].
  - rewrite ty_dsubst1_subst1.
    change (tm_dsubst1 r (app t F)) with (app (tm_dsubst1 r t) (tm_dsubst1 r F)).
    unfold F; rewrite fill_dsubst1; change (com A r' r cbot abort u) with (coe A r' r u).
    eapply E_app; [exact Htb | apply Typing.E_refl, has_ty_cof_weaken, HC].
Qed.

Lemma com_pi_body_subst1 A B r r' a t b u :
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  tm_subst (scons u var)
    (com (ty_subst (scons F (fun n => var (S n))) B) r r' a
       (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))))
  = com (ty_subst1 (fill A r' cbot abort u) B) r r' a
      (app t (fill A r' cbot abort u)) (app b (coe A r' r u)).
Proof.
  intros F; unfold F, coe; cbn [tm_subst].
  rewrite tm_subst_fill, ty_subst_comp, !tm_subst_ren, ty_subst_ren; cbn [tm_subst scons].
  assert (E : forall n, dlift (scons u var) (S n) = var n) by reflexivity.
  rewrite !(tm_subst_ext _ _ _ E), !(ty_subst_ext _ _ _ E), !ty_subst_id, !tm_subst_id.
  unfold ty_subst1; f_equal; apply ty_subst_ext; intros [|n]; cbn [scons]; [| reflexivity].
  now rewrite tm_subst_fill, ty_subst_ren, (ty_subst_ext _ _ _ E), ty_subst_id.
Qed.

Theorem com_pi_app phi Gamma A B r r' a t b u :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  has_ty phi Gamma u (ty_dsubst1 r' A) ->
  tm_eq phi Gamma (app (com_pi A B r r' a t b) u)
    (com (ty_subst1 (fill A r' cbot abort u) B) r r' a
       (app t (fill A r' cbot abort u)) (app b (coe A r' r u)))
    (ty_subst1 u (ty_dsubst1 r' B)).
Proof.
  intros HG H Hu; pose proof (has_ty_pi_body _ _ _ _ _ _ _ _ _ HG H) as Hbody.
  destruct H as (HP & _); pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  unfold ty_dsubst1 in HPr; cbn [ty_dsubst] in HPr; apply wf_pi_inv in HPr as [HAr _].
  rewrite <- com_pi_body_subst1; unfold com_pi; cbv zeta.
  exact (E_app_beta _ _ _ _ _ _ HAr Hbody Hu).
Qed.


(** * Σ types: projections *)

Theorem com_sigma_fst phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  tm_eq phi Gamma (fst (com_sigma A B r r' a t b)) (com A r r' a (fst t) (fst b))
    (ty_dsubst1 r' A).
Proof.
  intros HG H; destruct (com_sigma_parts _ _ _ _ _ _ _ _ _ HG H) as (HAr & HBr & H1 & H2).
  exact (E_fst_beta _ _ _ _ _ _ HAr HBr H1 H2).
Qed.

Theorem com_sigma_snd phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  tm_eq phi Gamma (snd (com_sigma A B r r' a t b))
    (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b))
    (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B)).
Proof.
  intros HG H; destruct (com_sigma_parts _ _ _ _ _ _ _ _ _ HG H) as (HAr & HBr & H1 & H2).
  exact (E_snd_beta _ _ _ _ _ _ HAr HBr H1 H2).
Qed.
