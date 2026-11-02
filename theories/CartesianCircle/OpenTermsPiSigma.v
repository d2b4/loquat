(** The term clause of C3's fundamental lemma of open terms for the
    rules of Π, Σ and path types and of [com]: computability at every
    instance and computable substitution ([ofund_tm]) of the
    conclusion from that of the premises.

    Source: Written here, following C2's OpenTermsPiSigma.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments; through it, following C1c's OpenFundamental.v
    (CartesianPiSigma), whose cases of these rules these are, and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Theorem 4.3 (Soundness, p. 17); OpenTerms.v.
    The proofs are LibCubical.OpenTermsPiSigma's and
    LibCubical.OpenTermsPathCom's, taken at C1a's and this row's syntax,
    judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenTerms, CartesianCircle.OpenKanGlue,
    CartesianCircle.KanTyping, LibCubical.OpenTermsPiSigma,
    LibCubical.OpenTermsPathCom, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenTerms OpenKanGlue.
From Loquat.CartesianCircle Require Import KanTyping.
From Loquat.LibCubical Require OpenTermsPiSigma OpenTermsPathCom.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenTermsPiSigma's and
    LibCubical.OpenTermsPathCom's, taken at C1a's and this row's syntax,
    judgments, computability, definitions and rules: [gen x] applies
    the first library's [x] to them, and [genp x] the second's. *)

Local Notation gen x := (x dim cof dsubst sat ty tm TPi TSigma lam app pair fst snd
  ty_dsubst tm_dsubst ty_ren tm_ren ty_subst tm_subst ty_subst1 tm_subst1 up scons in_ctx
  wf_ctx wf_ty has_ty tm_eq subst_ok ren_ok ocompty ocomp osub ocompfam ofund_ty ofund_tm
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  sat_comp ty_stage ty_stage_up tm_stage_up ty_subst1_up tm_subst1_up ty_dsubst_subst1
  ty_subst_subst1
  T_lam T_pair C_cons E_sym E_app_beta tm_eq_has_ty has_ty_wf_ty wf_ty_os has_ty_os
  subst_ok_up osub_ok osub_stage osub_scons ocompfam_inst ocompfam_here ocompty_pi ocomp_pi
  ocompty_sigma ocomp_pair ocomp_proj ocomp_app_here ocomp_typed ocomp_tm_eq).

Local Notation genp x := (x dim cof dvar d0 d1 dsubst dscons dup csubst cshift cshift_ctx
  entails sat ty tm TPath plam papp com ty_dsubst tm_dsubst ty_subst tm_subst ty_dsubst1
  tm_dsubst1 dshift_ctx dlift in_ctx wf_ctx wf_ty has_ty tm_eq subst_ok kan_ok ocompty
  ocomp ocomp_on osub ofund_ty ofund_tm
  (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  sat_up sat_comp sat_cons csubst_comp csubst_up_shift
  dctx_id dctx_comp dshift_ctx_dsubst dshift_ctx_dsubst1 ty_dsubst_comp tm_dsubst_comp
  tm_dsubst_id ty_dsubst_subst tm_dsubst_subst ty_dsubst_dsubst1 ty_subst_dsubst1
  ty_binder_inst tm_binder_inst binder_inst
  T_plam has_ty_os osub_ok osub_dlift osub_dsubst kan_ok_inst_ctx kan_ok_subst ocompty_path
  ocomp_path ocomp_plam ocompty_dsubst ocomp_com).

(** * Π and Σ *)

Lemma ofund_tm_lam phi Gamma A B t :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  ofund_ty phi Gamma A -> ofund_tm phi (A :: Gamma) t B ->
  ofund_tm phi Gamma (lam t) (TPi A B).
Proof. apply (gen LibCubical.OpenTermsPiSigma.ofund_tm_lam). Qed.

Lemma ofund_tm_app phi Gamma A B t u :
  ofund_tm phi Gamma t (TPi A B) -> ofund_tm phi Gamma u A ->
  ofund_tm phi Gamma (app t u) (ty_subst1 u B).
Proof. apply (gen LibCubical.OpenTermsPiSigma.ofund_tm_app). Qed.

Lemma ofund_tm_pair phi Gamma A B u v :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
  ofund_tm phi Gamma u A -> ofund_tm phi Gamma v (ty_subst1 u B) ->
  ofund_tm phi Gamma (pair u v) (TSigma A B).
Proof. apply (gen LibCubical.OpenTermsPiSigma.ofund_tm_pair). Qed.

Lemma ofund_tm_fst phi Gamma A B t :
  ofund_tm phi Gamma t (TSigma A B) -> ofund_tm phi Gamma (fst t) A.
Proof. apply (gen LibCubical.OpenTermsPiSigma.ofund_tm_fst). Qed.

Lemma ofund_tm_snd phi Gamma A B t :
  ofund_tm phi Gamma t (TSigma A B) -> ofund_tm phi Gamma (snd t) (ty_subst1 (fst t) B).
Proof. apply (gen LibCubical.OpenTermsPiSigma.ofund_tm_snd). Qed.

(** * Paths *)

Lemma ofund_tm_plam phi Gamma A t a0 a1 :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  ofund_tm (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  ofund_tm phi Gamma (plam t) (TPath A a0 a1).
Proof. apply (genp LibCubical.OpenTermsPathCom.ofund_tm_plam). Qed.

Lemma ofund_tm_papp phi Gamma A a0 a1 t r :
  ofund_tm phi Gamma t (TPath A a0 a1) -> ofund_tm phi Gamma (papp t r) (ty_dsubst1 r A).
Proof. apply (genp LibCubical.OpenTermsPathCom.ofund_tm_papp). Qed.

(** * Composition *)

Lemma ofund_tm_com phi Gamma A r r' a t b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  has_ty phi Gamma b (ty_dsubst1 r A) ->
  tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  ofund_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  ofund_tm phi Gamma b (ty_dsubst1 r A) ->
  ofund_tm phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof. apply (genp LibCubical.OpenTermsPathCom.ofund_tm_com). Qed.

(** * Examples *)

(** [λ x. x] is computable at [bool → bool] under no hypotheses. *)
Example ofund_tm_id_bool : ofund_tm [] [] (lam (var 0)) (TPi TBool TBool).
Proof.
  assert (HB : wf_ty [] [] TBool) by apply W_bool, C_nil.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | exact HB]).
  apply ofund_tm_lam; [exact HB | apply T_var; [exact HG | constructor] | apply ofund_ty_bool |].
  apply ofund_tm_var; [constructor | apply ofund_ty_bool].
Qed.
