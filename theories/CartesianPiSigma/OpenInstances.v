(** Instances and computable substitutions under binders, for the
    fundamental lemma of open terms of C1c (OpenFundamental.v): a
    judgment's binder of a dimension or of a term, after an instance of
    dimensions and a computable substitution, followed by a further
    substitution of dimensions and a renaming, is again an instance
    and a computable substitution; the premises of [com] hold at an
    instance; and the family of a Π or a Σ type whose parts are
    computable at every instance is computable.

    Source: Written here, following C1b's OpenFundamental.v
    (CartesianPaths), whose lemmas for the binder of a dimension and
    for the premises of [com] these restate for C1c's syntax, and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Remark 4.2 (5) (p. 17), by which the premises of the
    rules for Π and Σ come down to the computability of the family's
    parts at every instance.
    The proofs are LibCubical.OpenInstances's, taken at this row's
    syntax, judgments and computability.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.OpenSubst,
    CartesianPiSigma.CofStability, CartesianPiSigma.Injectivity,
    CartesianPiSigma.KanTyping, LibCubical.OpenInstances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export OpenSubst.
From Loquat.CartesianPiSigma Require Import CofStability Injectivity KanTyping.
From Loquat.LibCubical Require OpenInstances.
Import ListNotations.

(** The lemmas below are proved by LibCubical.OpenInstances's, taken at
    C1a's and this row's syntax, judgments, computability, definitions
    and rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar dsubst dscons dshift dup csubst cshift cshift_ctx
  cof_le sat ty tm var TPi ty_dsubst tm_dsubst ty_ren tm_ren ty_subst tm_subst ty_dsubst1
  tm_dsubst1 ty_subst1 dshift_ctx dlift up scons in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq
  subst_ok ren_ok kan_ok ocompty ocomp osub ocompfam
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  dup_dscons sat_shift sat_comp sat_le cof_le_shift cof_le_cons
  in_there dctx_id dctx_comp dctx_dscons_dshift ty_dsubst_id ty_dsubst_comp
  ty_dsubst_dup_dscons tm_dsubst_comp tm_dsubst_ext tm_dsubst_dscons_dshift ty_dsubst_subst
  tm_dsubst_subst tm_dsubst_ren tm_ren_comp tm_ren_ext ty_ren_subst tm_ren_subst
  ty_subst_ren ty_subst_ext tm_subst_ext ty_subst1_up ty_subst_dsubst1 tm_subst_dsubst1
  W_pi wf_pi_inv wf_ctx_dshift wf_ctx_cof_weaken wf_ty_dsubst wf_ty_ren
  (proj1 (proj2 judg_cof_le)) (proj1 (proj2 (proj2 judg_cof_le)))
  (proj2 (proj2 (proj2 (proj2 judg_cof_le)))) subst_ok_dshift subst_ok_cof
  (proj1 (proj2 judg_subst)) (proj1 (proj2 (proj2 judg_subst)))
  (proj2 (proj2 (proj2 (proj2 judg_subst)))) ty_eq_subst1_arg kan_ok_dsubst ocomp_typed
  osub_ok osub_dsubst osub_ren osub_scons wf_ty_os ocompfam_stage).

(** * Going under a binder of a dimension *)

(** An instance of a judgment's binder of a dimension, after an
    instance [ρ] and a computable substitution [τ], is an instance
    and a computable substitution of the judgment under the binder. *)
Lemma binder_inst phi Gamma rho tau Delta rho' r :
  sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
  osub (fun n => tm_dsubst rho' (tau n))
    (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta).
Proof. apply (gen LibCubical.OpenInstances.binder_inst). Qed.

Lemma ty_binder_inst r rho' tau rho A :
  ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
  = ty_subst (fun n => tm_dsubst rho' (tau n))
      (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A).
Proof. apply (gen LibCubical.OpenInstances.ty_binder_inst). Qed.

Lemma tm_binder_inst r rho' tau rho t :
  tm_dsubst (dscons r rho') (tm_subst (dlift tau) (tm_dsubst (dup rho) t))
  = tm_subst (fun n => tm_dsubst rho' (tau n))
      (tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t).
Proof. apply (gen LibCubical.OpenInstances.tm_binder_inst). Qed.

(** * A stage of an instance and a substitution *)

(** After an instance [ρ] and a substitution [τ], a substitution of
    dimensions [ρ'] and a renaming [ξ] give the instance [ρ'∘ρ] and the
    substitution [ξ∘ρ'∘τ]. *)
Lemma ty_stage xi rho' tau rho A :
  ty_ren xi (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A)))
  = ty_subst (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
      (ty_dsubst (fun m => dsubst rho' (rho m)) A).
Proof. apply (gen LibCubical.OpenInstances.ty_stage). Qed.

Lemma tm_stage xi rho' tau rho t :
  tm_ren xi (tm_dsubst rho' (tm_subst tau (tm_dsubst rho t)))
  = tm_subst (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
      (tm_dsubst (fun m => dsubst rho' (rho m)) t).
Proof. apply (gen LibCubical.OpenInstances.tm_stage). Qed.

Lemma up_stage xi rho' tau n :
  tm_ren (up_ren xi) (tm_dsubst rho' (up tau n))
  = up (fun n => tm_ren xi (tm_dsubst rho' (tau n))) n.
Proof. apply (gen LibCubical.OpenInstances.up_stage). Qed.

Lemma ty_stage_up xi rho' tau rho B :
  ty_ren (up_ren xi) (ty_dsubst rho' (ty_subst (up tau) (ty_dsubst rho B)))
  = ty_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
      (ty_dsubst (fun m => dsubst rho' (rho m)) B).
Proof. apply (gen LibCubical.OpenInstances.ty_stage_up). Qed.

Lemma tm_stage_up xi rho' tau rho t :
  tm_ren (up_ren xi) (tm_dsubst rho' (tm_subst (up tau) (tm_dsubst rho t)))
  = tm_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
      (tm_dsubst (fun m => dsubst rho' (rho m)) t).
Proof. apply (gen LibCubical.OpenInstances.tm_stage_up). Qed.

Lemma osub_stage rho tau Gamma Delta rho' xi Delta' :
  osub tau (dctx rho Gamma) Delta -> ren_ok xi (dctx rho' Delta) Delta' ->
  wf_ctx [] Delta' ->
  osub (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
    (dctx (fun m => dsubst rho' (rho m)) Gamma) Delta'.
Proof. apply (gen LibCubical.OpenInstances.osub_stage). Qed.

(** A computable substitution restricted to the tail of its context. *)
Lemma osub_tail tau A Gamma Delta :
  osub tau (A :: Gamma) Delta -> osub (fun n => tau (S n)) Gamma Delta.
Proof. apply (gen LibCubical.OpenInstances.osub_tail). Qed.

(** * The premises of [com] at an instance and a substitution *)

Lemma kan_ok_inst_ctx phi Gamma A r r' a t b rho :
  kan_ok phi Gamma A r r' a t b -> sat rho phi ->
  kan_ok [] (dctx rho Gamma) (ty_dsubst (dup rho) A) (dsubst rho r) (dsubst rho r')
    (csubst rho a) (tm_dsubst (dup rho) t) (tm_dsubst rho b).
Proof. apply (gen LibCubical.OpenInstances.kan_ok_inst_ctx). Qed.

Lemma kan_ok_subst Gamma Delta tau A r r' a t b :
  kan_ok [] Gamma A r r' a t b -> subst_ok [] tau Gamma Delta -> wf_ctx [] Delta ->
  kan_ok [] Delta (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t)
    (tm_subst tau b).
Proof. apply (gen LibCubical.OpenInstances.kan_ok_subst). Qed.

(** * The family of a Π or a Σ type *)

(** Computability of a type at every instance and computable
    substitution, the statement of the fundamental lemma for types. *)
Definition ofund_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompty Delta (ty_subst tau (ty_dsubst rho A)).

(** A family whose parts are computable at every instance is
    computable, the equality of its instances at equal arguments
    coming from its well-formedness. *)
Lemma ocompfam_inst phi Gamma A B rho tau Delta :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
  sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B)).
Proof. apply (gen LibCubical.OpenInstances.ocompfam_inst). Qed.

Lemma ocompty_bool_wf Delta : wf_ctx [] Delta -> ocompty Delta TBool.
Proof. intros HD; apply ocompty_bool; split; [exact HD | split; [now apply W_bool | exact I]]. Qed.

(** A computable family at the stage itself. *)
Lemma ocompfam_here Gamma A B :
  ocompfam Gamma A B -> wf_ctx [] Gamma ->
  ocompty Gamma A /\ (forall a, ocomp Gamma A a -> ocompty Gamma (ty_subst1 a B)).
Proof. apply (gen LibCubical.OpenInstances.ocompfam_here). Qed.

(** * Examples *)

(** The identity substitution of the empty context is computable. *)
Example osub_nil : osub var [] [].
Proof. split; [apply C_nil | intros n A Hn; inversion Hn]. Qed.
