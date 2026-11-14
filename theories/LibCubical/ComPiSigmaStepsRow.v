(** The Kan equations of the cubical rows' Σ and Π types after one
    elimination, generic over the terms and the judgments: the premises
    of [com] under renaming of term variables; [com_pi] applied to a
    term [u] is a [com] in the family at the filler of the coercion of
    [u], with its premises; and the projections of [com_sigma] are its
    two [com]s. A module type [ComPiSigmaStepsJudgments] extends
    `ComPiSigmaTypingRow.v`'s [ComPiSigmaJudgments] by the row's
    substitution of terms, its computations through [com], application,
    variables and [abort], as laws, and the laws, rules and lemmas the
    proofs use; a functor [Make] over it proves the theorems. A rung's
    `RowComPiSigmaSteps.v` gives the fields, and its
    `ComPiSigmaSteps.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C4's [ComPiSigmaSteps.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), with each step by computation on the row's
    syntax a law of the module type, written for the equations of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.8 (Σ, p. 445)
    and §2.9 (Π, p. 446), by their β rules. The module type and functor
    follow the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical Require ComPiSigmaTypingRow.

(** [ComPiSigmaJudgments], with the row's substitution of terms and of
    one term, its lift under a dimension binder, their computations,
    and the laws, rules and lemmas of `ComPiSigmaSteps.v`'s proofs. *)
Module Type ComPiSigmaStepsJudgments.
  Include Loquat.LibCubical.ComPiSigmaTypingRow.ComPiSigmaJudgments.

  (** The row's substitution of terms, of one term, and its lift under a
      binder of a dimension. *)
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline tm_subst1 : tm -> tm -> tm.
  Parameter Inline dlift : (nat -> tm) -> nat -> tm.

  (** Their computations, which the row proves by [eq_refl]. *)
  Parameter Inline tm_subst1_def : forall u t, tm_subst1 u t = tm_subst (scons u var) t.
  Parameter Inline tm_subst_com : forall tau A r r' a t b,
    tm_subst tau (com A r r' a t b)
    = com (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
  Parameter Inline tm_subst_app : forall tau t u,
    tm_subst tau (app t u) = app (tm_subst tau t) (tm_subst tau u).
  Parameter Inline tm_subst_var : forall tau n, tm_subst tau (var n) = tau n.
  Parameter Inline tm_subst_abort : forall tau, tm_subst tau abort = abort.
  Parameter Inline dlift_scons_S : forall u n, dlift (scons u var) (S n) = var n.

  (** The row's laws of substitution of terms. *)
  Parameter Inline tm_subst_fill : forall tau A r a t b,
    tm_subst (dlift tau) (fill A r a t b)
    = fill (ty_subst (dlift tau) A) r a (tm_subst (dlift tau) t) (tm_subst tau b).
  Parameter Inline ty_subst_comp : forall A tau rho,
    ty_subst tau (ty_subst rho A) = ty_subst (fun n => tm_subst tau (rho n)) A.
  Parameter Inline tm_subst_ren : forall t tau xi,
    tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t.
  Parameter Inline tm_subst_ext : forall t tau rho,
    (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t.
  Parameter Inline ty_subst_id : forall A, ty_subst var A = A.
  Parameter Inline tm_subst_id : forall t, tm_subst var t = t.
  Parameter Inline tm_ren_dsubst1 : forall xi r t,
    tm_ren xi (tm_dsubst1 r t) = tm_dsubst1 r (tm_ren xi t).

  (** The row's rules, and the lemmas of its judgments that the proofs
      use, from its renaming and its [ComPiSigmaTyping.v]. *)
  Parameter Inline E_app_beta : forall phi Gamma A B t u,
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B).
  Parameter Inline E_fst_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> tm_eq phi Gamma (fst (pair u v)) u A.
  Parameter Inline E_snd_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) ->
    tm_eq phi Gamma (snd (pair u v)) v (ty_subst1 u B).
  Parameter Inline ren_ok_dshift : forall xi Gamma Delta,
    ren_ok xi Gamma Delta -> ren_ok xi (dshift_ctx Gamma) (dshift_ctx Delta).
  Parameter Inline has_ty_ren : forall phi Gamma Delta xi t A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
    has_ty phi Gamma t A -> has_ty phi Delta (tm_ren xi t) (ty_ren xi A).
  Parameter Inline ty_dsubst1_subst1 : forall s u C,
    ty_dsubst1 s (ty_subst1 u C) = ty_subst1 (tm_dsubst1 s u) (ty_dsubst1 s C).
  Parameter Inline has_ty_pi_body : forall phi Gamma A B r r' a t b,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
    let F := fill (ty_ren S A) r' cbot abort (var 0) in
    has_ty phi (ty_dsubst1 r' A :: Gamma)
      (com (ty_subst (scons F (fun n => var (S n))) B) r r' a
         (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))))
      (ty_dsubst1 r' B).
  Parameter Inline com_sigma_parts : forall phi Gamma A B r r' a t b,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
    wf_ty phi Gamma (ty_dsubst1 r' A) /\
    wf_ty phi (ty_dsubst1 r' A :: Gamma) (ty_dsubst1 r' B) /\
    has_ty phi Gamma (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' A) /\
    has_ty phi Gamma
      (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b))
      (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B)).
End ComPiSigmaStepsJudgments.

Module Make (Import R : ComPiSigmaStepsJudgments).

(** * Renaming *)

Theorem kan_ok_ren xi phi Gamma Delta A r r' a t b :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> kan_ok phi Gamma A r r' a t b ->
  kan_ok phi Delta (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b).
Proof.
  rewrite !kan_ok_def; intros Hxi HD (HA & Ht & Hb & Htb).
  pose proof (ren_ok_dshift _ _ _ Hxi) as Hxi'; pose proof (wf_ctx_dshift_cofs _ _ HD) as HD'.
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
  rewrite kan_ok_def in H; destruct H as (HP & Ht & Hb & Htb).
  apply wf_pi_inv in HP as [HA HB].
  pose proof (kan_ok_coe _ _ _ r' r _ HA Hu) as HK.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ HK) as HF.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as HC.
  rewrite <- coe_def in HC.
  set (F := fill A r' cbot abort u) in *.
  rewrite ty_dsubst1_pi in Hb, Htb.
  rewrite kan_ok_def; repeat split.
  - exact (wf_ty_subst1 _ _ _ _ _ (wf_ctx_dshift_cofs _ _ HG) HB HF).
  - eapply T_app; [exact Ht | apply has_ty_cof_weaken, HF].
  - rewrite ty_dsubst1_subst1; unfold F; rewrite fill_dsubst1, <- coe_def.
    eapply T_app; [exact Hb | exact HC].
  - rewrite ty_dsubst1_subst1, tm_dsubst1_app.
    unfold F; rewrite fill_dsubst1, <- coe_def.
    eapply E_app; [exact Htb | apply E_refl, has_ty_cof_weaken, HC].
Qed.

Lemma com_pi_body_subst1 A B r r' a t b u :
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  tm_subst (scons u var)
    (com (ty_subst (scons F (fun n => var (S n))) B) r r' a
       (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))))
  = com (ty_subst1 (fill A r' cbot abort u) B) r r' a
      (app t (fill A r' cbot abort u)) (app b (coe A r' r u)).
Proof.
  intros F; unfold F; rewrite !coe_def, tm_subst_com, !tm_subst_app, tm_subst_com.
  rewrite tm_subst_fill, ty_subst_comp, !tm_subst_ren, ty_subst_ren.
  rewrite !tm_subst_abort, !tm_subst_var, !scons_0.
  assert (E : forall n, dlift (scons u var) (S n) = var n) by exact (dlift_scons_S u).
  assert (E' : forall n, scons u var (S n) = var n) by (intros; apply scons_S).
  rewrite !(tm_subst_ext _ _ _ E), !(ty_subst_ext _ _ _ E), (tm_subst_ext _ _ _ E').
  rewrite !ty_subst_id, !tm_subst_id.
  rewrite ty_subst1_def; f_equal; apply ty_subst_ext; intros [|n].
  - rewrite !scons_0, tm_subst_fill, ty_subst_ren, (ty_subst_ext _ _ _ E), ty_subst_id.
    now rewrite tm_subst_abort, tm_subst_var, scons_0.
  - now rewrite !scons_S, tm_subst_var, dlift_scons_S.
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
  rewrite kan_ok_def in H; destruct H as (HP & _).
  pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  rewrite ty_dsubst1_pi in HPr; apply wf_pi_inv in HPr as [HAr _].
  rewrite <- com_pi_body_subst1, com_pi_def, <- tm_subst1_def.
  exact (E_app_beta _ _ _ _ _ _ HAr Hbody Hu).
Qed.

(** * Σ types: projections *)

Theorem com_sigma_fst phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  tm_eq phi Gamma (fst (com_sigma A B r r' a t b)) (com A r r' a (fst t) (fst b))
    (ty_dsubst1 r' A).
Proof.
  intros HG H; destruct (com_sigma_parts _ _ _ _ _ _ _ _ _ HG H) as (HAr & HBr & H1 & H2).
  rewrite com_sigma_def; exact (E_fst_beta _ _ _ _ _ _ HAr HBr H1 H2).
Qed.

Theorem com_sigma_snd phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  tm_eq phi Gamma (snd (com_sigma A B r r' a t b))
    (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b))
    (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B)).
Proof.
  intros HG H; destruct (com_sigma_parts _ _ _ _ _ _ _ _ _ HG H) as (HAr & HBr & H1 & H2).
  rewrite com_sigma_def; exact (E_snd_beta _ _ _ _ _ _ HAr HBr H1 H2).
Qed.

End Make.
