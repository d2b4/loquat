(** The judgments of C5 at an instance, and a term of C5's gluing family
    (Gluing.v) glued along the completeness model, toward the glued
    substitutions of GluingEnv.v. A judgment holds at a stage satisfying its
    cofibration hypotheses, and a term glued at a closure is glued at any
    closure equal to it in the model. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingEnvModel.v
    (CartesianUniverses), whose header gives the sources. Departure: the
    stage hypotheses are NbeSat.v's [csat], whose instances hold under
    none by C1a-Conj's completeness of entailment ([csat_le]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Export GluingEquivFun.
From Loquat.CartesianTarget Require Import GluingTeq.
Import ListNotations.

(** * Judgments at an instance *)

(** A stage satisfying hypotheses makes their instances hold under none. *)
Lemma csat_le rho phi :
  csat rho phi -> CartesianInterval_Conj.Stability.cof_le [] (map (csubst rho) phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c' & <- & Hc').
  apply CartesianInterval_Conj.Decision.entails_complete; intros sigma _.
  apply CartesianInterval_Conj.Semantics.sat_csubst, CartesianInterval_Conj.Semantics.sat_mono, H, Hc'.
Qed.

(** Satisfaction under a dimension binder. *)
Lemma csat_up rho phi : csat rho phi -> csat (dup rho) (cshift_ctx phi).
Proof.
  intros H c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc.
  destruct Hc as (c' & <- & Hc'); exact (CartesianInterval_Conj.Semantics.sat_shift _ _ (H c' Hc')).
Qed.

Lemma wf_ty_inst phi Gamma A rho :
  wf_ty phi Gamma A -> csat rho phi -> wf_ty [] (dctx rho Gamma) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 judg_cof_le) _ _ _
    (proj1 (proj2 judg_dsubst) _ _ _ H rho) _ (csat_le _ _ Hs)).
Qed.

Lemma has_ty_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> csat rho phi ->
  has_ty [] (dctx rho Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _
    (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H rho) _ (csat_le _ _ Hs)).
Qed.

Lemma ty_eq_inst phi Gamma A B rho :
  ty_eq phi Gamma A B -> csat rho phi ->
  ty_eq [] (dctx rho Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
    (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H rho) _ (csat_le _ _ Hs)).
Qed.

Lemma tm_eq_inst phi Gamma t u A rho :
  tm_eq phi Gamma t u A -> csat rho phi ->
  tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
    (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho) _ (csat_le _ _ Hs)).
Qed.

(** * A term glued along the model *)

(** A term glued at a closure is glued at any closure equal to it in the model,
    the model giving that closure's derivation. *)
Theorem gl_model l k A rho delta A' rho' delta' Gamma T u c c' : cereg rho -> cereg rho' ->
  cteq k A rho delta A' rho' delta' -> cper A' rho' delta' c c' ->
  gl l A rho delta Gamma T u c -> gl (max l k) A' rho' delta' Gamma T u c'.
Proof.
  intros Gr Gr' C Hc H.
  refine (gl_along _ k _ _ _ _ _ _ _ _ _ _ _ Gr Gr' C Hc _ (gl_cumu _ _ _ _ _ _ _ _ _ (Nat.le_max_l l k) H)).
  intros s; destruct C as (R & D).
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D Gr Gr' s) as (R' & D' & _).
  destruct (glu_of_teq_r _ _ _ _ _ _ _ _ D' (cereg_shift s _ Gr) (cereg_shift s _ Gr')) as (P & E & F).
  exists P, E; exact (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_r l k) F).
Qed.

(** A type glued at a closure is glued at any closure equal to it in the model. *)
Theorem gty_model l k A rho delta A' rho' delta' Gamma T : cereg rho -> cereg rho' ->
  cteq k A rho delta A' rho' delta' -> gty l A rho delta Gamma T -> gty (max l k) A' rho' delta' Gamma T.
Proof.
  intros Gr Gr' (R & D) H s.
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D Gr Gr' s) as (R' & D' & _).
  destruct (H s) as (P & E & D1 & He).
  destruct (glu_of_teq_r _ _ _ _ _ _ _ _ D' (cereg_shift s _ Gr) (cereg_shift s _ Gr')) as (P' & E' & F).
  exists P', E'; split; [exact (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_r l k) F) |].
  destruct (glu_agree (max l k) _ _ _ _ _ _ R' P E P' E' (teq_cumu_max_r _ _ _ _ _ _ _ _ _ D')
    (cereg_shift _ _ Gr) (cereg_shift _ _ Gr')
    (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_l _ _) D1) (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_r l k) F)) as [Ag _].
  exact (proj1 (Ag _ _) He).
Qed.
