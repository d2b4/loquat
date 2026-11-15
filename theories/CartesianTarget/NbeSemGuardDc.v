(** Guarded judgments of C5's completeness model (NbeSemGuard.v) at
    every substitution of dimensions ([cgv_eq]), as C4's fundamental
    lemma states its judgments (NbeFundMotive.v's [cv_eq]): at the
    identity, at every further substitution of dimensions, and at the
    dimension shift, the context under a dimension binder. [idJ_pair]
    types its compositions there: [sgen_line]'s line is the weakened
    [ty_dshift A], Kan at every substitution of dimensions by
    NbeValidSubst.v's [ckv_subst] ([ckv_wk]); and [transport]'s path
    and tube premises at the dimension-shifted context come from the
    path and the base at every substitution of dimensions and the
    path's constancy where its cofibration holds
    ([cgsem_transport_dc_cong]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's TransportTyping.v
    ([has_ty_idJ_pair]), whose premises of [has_ty_transport] these
    restate over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanLineAll NbeSemGuardSigma NbeValidSubst ScontrData.
From Loquat.CartesianTarget Require Export NbeSemGuardTransport.
Import ListNotations.

(** * At every substitution of dimensions *)

Definition cgv_eq phi Gamma PT cg kg (t u : tm) (A : ty) : Prop :=
  forall zeta, cgsem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta PT)
    (csubst zeta cg) (tm_dsubst zeta kg) (tm_dsubst zeta t) (tm_dsubst zeta u) (ty_dsubst zeta A).

Lemma cgv_at phi Gamma PT cg kg t u A :
  cgv_eq phi Gamma PT cg kg t u A -> cgsem_tm_eq phi Gamma PT cg kg t u A.
Proof.
  intros H; specialize (H dvar).
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id,
    csubst_id, !tm_dsubst_id, !ty_dsubst_id in H.
  exact H.
Qed.

Lemma cgv_dsubst zeta phi Gamma PT cg kg t u A : cgv_eq phi Gamma PT cg kg t u A ->
  cgv_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta PT) (csubst zeta cg)
    (tm_dsubst zeta kg) (tm_dsubst zeta t) (tm_dsubst zeta u) (ty_dsubst zeta A).
Proof.
  intros H zeta'; specialize (H (fun n => dsubst zeta' (zeta n))).
  rewrite !map_map, (map_ext _ _ (csubst_comp zeta' zeta)), (map_ext _ _ (fun B => ty_dsubst_comp B zeta' zeta)),
    csubst_comp, !tm_dsubst_comp, !ty_dsubst_comp.
  exact H.
Qed.

Lemma cgv_dshift phi Gamma PT cg kg t u A : cgv_eq phi Gamma PT cg kg t u A ->
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (tm_dshift t) (tm_dshift u) (ty_dshift A).
Proof. intros H; exact (H dshift). Qed.

Lemma cgv_le psi phi Gamma PT cg kg t u A : cof_le psi phi ->
  cgv_eq phi Gamma PT cg kg t u A -> cgv_eq psi Gamma PT cg kg t u A.
Proof. intros Hi H zeta; exact (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cof_le_csubst _ _ zeta Hi) (H zeta)). Qed.

(** * Weakening, Kan at every substitution of dimensions *)

Lemma csem_subst_dc_wk phi Gamma P :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P)) ->
  csem_subst_dc phi (P :: Gamma) (fun k => var (S k)) Gamma.
Proof. intros HP zeta; exact (csem_subst_wk _ _ _ (HP zeta)). Qed.

(** A type valid at [Γ], weakened to [P :: Γ], as [idJ_pair]'s [A]
    under the pair's path. *)
Lemma ckv_wk phi Gamma P A A' :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P)) ->
  ckv phi Gamma A A' -> ckv phi (P :: Gamma) (ty_ren S A) (ty_ren S A').
Proof.
  intros HP K; pose proof (ckv_subst _ _ _ _ _ _ (csem_subst_dc_wk _ _ _ HP) K) as H.
  rewrite !ty_subst_var_ren in H; exact H.
Qed.

(** A family over [B :: Γ], weakened under its head to
    [ty_ren S B :: P :: Γ], as [idJ_pair]'s motive under the pair's
    path. *)
Lemma ckv_wk_up phi Gamma P B C C' :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P)) ->
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta (P :: Gamma)) (ty_dsubst zeta (ty_ren S B))) ->
  ckv phi (B :: Gamma) C C' ->
  ckv phi (ty_ren S B :: P :: Gamma) (ty_ren (up_ren S) C) (ty_ren (up_ren S) C').
Proof.
  intros HP HB K; rewrite <- ty_subst_var_ren in HB.
  pose proof (ckv_subst _ _ _ _ _ _ (csem_subst_dc_up _ _ _ _ _ (csem_subst_dc_wk _ _ _ HP) HB) K) as H.
  assert (E : forall n, up (fun k => var (S k)) n = var (up_ren S n)) by (intros [| n]; reflexivity).
  rewrite !(ty_subst_ext _ _ _ E), !ty_subst_var_ren in H; exact H.
Qed.

(** The line of a composition, as [sgen_line]'s [ty_dshift A]. *)
Lemma ckv_dshift phi Gamma A A' : ckv phi Gamma A A' ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift A').
Proof. intros K; exact (ckv_dsubst _ dshift _ _ _ K). Qed.

(** * Transport from judgments at every substitution of dimensions *)

(** [cgsem_transport_cong]'s premises under the dimension binder: the
    path at [dvar 0] from the path at the dimension shift, and the tube
    from the base there, converted along the path's constancy at [u]
    where [a] holds. *)
Theorem cgsem_transport_dc_cong phi Gamma PT cg kg S C C' a a' q q' u v b b' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv phi (S :: PT :: Gamma) C C' ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cgv_eq phi Gamma PT cg kg q q' (TPath (ty_dshift S) u v) ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (papp (tm_dshift q) (dvar 0)) (tm_dshift u) (ty_dshift S) ->
  cgv_eq phi Gamma PT cg kg b b' (ty_subst1 u C) ->
  cgsem_tm_eq phi Gamma PT cg kg (transport C a q b) (transport C' a' q' b') (ty_subst1 v C).
Proof.
  intros HU K Ha Ha' Hq Hk Hb.
  pose proof (ckv_dshift _ _ _ _ K) as K1.
  pose proof (cgv_dshift _ _ _ _ _ _ _ _ Hq) as Hq1; rewrite ty_dshift_path in Hq1.
  pose proof (cgsem_papp _ _ _ _ _ _ _ _ _ _ (dvar 0) (dvar 0) Hq1 (E_refl _ _)) as Hw.
  rewrite ty_dsubst1_shift in Hw.
  pose proof (cgv_dshift _ _ _ _ _ _ _ _ Hb) as Hb1.
  change (ty_dshift (ty_subst1 u C)) with (ty_dsubst dshift (ty_subst1 u C)) in Hb1;
    rewrite ty_dsubst_subst1 in Hb1.
  assert (HC1 : csem_ty_eq (cshift a :: cshift_ctx phi) (dshift_ctx (S :: PT :: Gamma))
    (ty_dshift C) (ty_dshift C)).
  { refine (csem_ty_le _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ (ckv_eq _ _ _ _ K1))); intros z Hz; apply E_hyp; now right. }
  pose proof (cgv_at _ _ _ _ _ _ _ _ Hq) as Hq0.
  refine (cgsem_transport_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HU K1 (csem_ty_wf_l _ _ _ _ (ckv_eq _ _ _ _ K))
    Ha Ha' (cgsem_tm_trans _ _ _ _ _ _ _ _ _ Hq0 (cgsem_tm_sym _ _ _ _ _ _ _ _ Hq0)) Hw _
    (cgv_at _ _ _ _ _ _ _ _ Hb)).
  refine (cgsem_tm_conv _ _ _ _ _ _ _ _ _ _ (cgsem_ty_subst1 _ _ _ _ _ _ _ _ _ _ HC1 (cgsem_tm_sym _ _ _ _ _ _ _ _ Hk))).
  refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ Hb1); intros z Hz; apply E_hyp; now right.
Qed.

Theorem cgsem_transport_dc phi Gamma PT cg kg S C a q u v b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv phi (S :: PT :: Gamma) C C ->
  cgv_eq phi Gamma PT cg kg q q (TPath (ty_dshift S) u v) ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (papp (tm_dshift q) (dvar 0)) (tm_dshift u) (ty_dshift S) ->
  cgv_eq phi Gamma PT cg kg b b (ty_subst1 u C) ->
  cgsem_tm_eq phi Gamma PT cg kg (transport C a q b) (transport C a q b) (ty_subst1 v C).
Proof.
  intros HU K; apply (cgsem_transport_dc_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HU K);
    apply E_hyp; left; reflexivity.
Qed.

(** * Examples *)

(** NbeSemGuard.v's boolean guarded by [true] where [⊤] holds, at every
    substitution of dimensions. *)
Example cgv_head_true : cgv_eq [ctop] [] TBool ctop ttrue (var 0) ttrue TBool.
Proof. intros zeta; exact cgsem_head_true. Qed.
