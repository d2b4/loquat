(** [idJ_pair] in the guarded judgments of C5's completeness model
    (NbeSemGuard.v): [J] at a pair [(a0, (α, p))], the transport of its
    base along [scontr_path], typed from the pair's data at every
    substitution of dimensions (NbeSemGuardSdata.v's [cgsdata]), with
    [scontr_path] at every substitution of dimensions, also between two
    pairs' data ([cgv_scontr_path_cong]), congruent in its motive, base
    and pair's data ([cgsem_idJ_pair_cong], at two pairs' data related
    by NbeSemGuardScontrCong.v's [cgsrel], types and motives related by
    NbeKanPair.v's [ckp]). [vidJ] evaluates
    [idJ_pair] with the pair's path as the guarded head of the context,
    so this judgment gives [idJ]'s rules at a pair. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's TransportTyping.v
    ([has_ty_idJ_pair]), restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanLineAll TypingLaws NbeKanValidDsubst NbeKanPair.
From Loquat.CartesianTarget Require Export NbeSemGuardScontrCong.

(** * At every substitution of dimensions *)

Lemma csem_has_ty_dc_dsubst zeta' phi Gamma t A :
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (ty_dsubst zeta A)) ->
  forall zeta, csem_has_ty (map (csubst zeta) (map (csubst zeta') phi)) (dctx zeta (dctx zeta' Gamma))
    (tm_dsubst zeta (tm_dsubst zeta' t)) (ty_dsubst zeta (ty_dsubst zeta' A)).
Proof.
  intros H zeta; specialize (H (fun n => dsubst zeta (zeta' n))).
  rewrite !map_map, (map_ext _ _ (csubst_comp zeta zeta')), (map_ext _ _ (fun B => ty_dsubst_comp B zeta zeta')),
    !tm_dsubst_comp, !ty_dsubst_comp.
  exact H.
Qed.

Theorem cgv_scontr_path phi Gamma PT cg kg A a0 a1 a p :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  cgsdata phi Gamma PT cg kg A a0 a1 a p -> ckv phi (PT :: Gamma) A A ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta (PT :: Gamma)) (tm_dsubst zeta a1)
     (ty_dsubst zeta A)) ->
  cgv_eq phi Gamma PT cg kg (scontr_path A a p) (scontr_path A a p)
    (TPath (ty_dshift (singleton A a1)) (pair a1 (trefl a1)) (pair a0 (idpair a p))).
Proof.
  intros HU D K Ha1 zeta.
  rewrite tm_dsubst_scontr_path; cbn [ty_dsubst tm_dsubst].
  rewrite ty_dsubst_up_shift, ty_dsubst_singleton, tm_dsubst_trefl.
  exact (cgsem_scontr_path _ _ _ _ _ _ _ _ _ _ (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _ D) HU
    (ckv_dsubst _ zeta _ _ _ K) (Ha1 zeta) (csem_has_ty_dc_dsubst zeta _ _ _ _ Ha1 dshift)).
Qed.

(** [scontr_path] congruent at every substitution of dimensions, as
    NbeSemGuardIdJ.v's [cgv_scontr_path]. *)
Theorem cgv_scontr_path_cong phi Gamma PT cg kg A A' a0 a1 a0' a1' a a' p p' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  cgsdata phi Gamma PT cg kg A a0 a1 a p -> cgsdata phi Gamma PT cg kg A' a0' a1' a' p' ->
  cgsrel phi Gamma PT cg kg A a0 a1 a a' p p' -> ckp phi (PT :: Gamma) A A' ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta (PT :: Gamma)) (tm_dsubst zeta a1)
     (ty_dsubst zeta A)) ->
  cgv_eq phi Gamma PT cg kg (scontr_path A a p) (scontr_path A' a' p')
    (TPath (ty_dshift (singleton A a1)) (pair a1 (trefl a1)) (pair a0 (idpair a p))).
Proof.
  intros HU D D' R K Ha1 zeta.
  rewrite !tm_dsubst_scontr_path; cbn [ty_dsubst tm_dsubst].
  rewrite ty_dsubst_up_shift, ty_dsubst_singleton, tm_dsubst_trefl.
  exact (cgsem_scontr_path_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _ D) (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _ D')
    (cgsrel_dsubst zeta _ _ _ _ _ _ _ _ _ _ _ _ R) HU (ckp_dsubst zeta _ _ _ _ K) (Ha1 zeta)
    (csem_has_ty_dc_dsubst zeta _ _ _ _ Ha1 dshift)).
Qed.

(** * [J] at a pair *)

Theorem cgsem_idJ_pair_cong phi Gamma PT cg kg A A' a0 a1 a0' a1' a a' p p' C C' c c' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  cgsdata phi Gamma PT cg kg A a0 a1 a p -> cgsdata phi Gamma PT cg kg A' a0' a1' a' p' ->
  cgsrel phi Gamma PT cg kg A a0 a1 a a' p p' -> ckp phi (PT :: Gamma) A A' ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta (PT :: Gamma)) (tm_dsubst zeta a1)
     (ty_dsubst zeta A)) ->
  ckp phi (singleton A a1 :: PT :: Gamma) C C' ->
  cgv_eq phi Gamma PT cg kg c c' (ty_subst1 (pair a1 (trefl a1)) C) ->
  cgsem_tm_eq phi Gamma PT cg kg (idJ_pair A C c a p) (idJ_pair A' C' c' a' p')
    (ty_subst1 (pair a0 (idpair a p)) C).
Proof.
  intros HU D D' R K' Ha1 KC Hc; unfold idJ_pair; pose proof (ckp_l _ _ _ _ K') as K.
  refine (cgsem_transport_dc_cong _ _ _ _ _ (singleton A a1) C C' a a' (scontr_path A a p)
    (scontr_path A' a' p') (pair a1 (trefl a1)) (pair a0 (idpair a p)) c c' HU KC (proj1 (proj1 R))
    (proj2 (proj1 R)) (cgv_scontr_path_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HU D D' R K' Ha1) _ Hc).
  (* Where [α] holds, the path is constant at [(a1, refl)]. *)
  assert (Hi : cof_le (cshift a :: cshift_ctx phi) (cshift_ctx phi)) by apply cof_le_tl.
  assert (Hi2 : cof_le (cshift_ctx (cshift a :: cshift_ctx phi)) (cshift_ctx (cshift_ctx phi)))
    by apply cof_le_tl.
  change (tm_dshift (scontr_path A a p)) with (tm_dsubst dshift (scontr_path A a p));
    rewrite tm_dsubst_scontr_path.
  change (tm_dshift (pair a1 (trefl a1))) with (pair (tm_dshift a1) (tm_dsubst dshift (trefl a1)));
    rewrite tm_dsubst_trefl.
  change (ty_dshift (singleton A a1)) with (ty_dsubst dshift (singleton A a1));
    rewrite ty_dsubst_singleton.
  exact (cgsem_scontr_path_cof _ _ _ _ _ _ _ _ _ _
    (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Hi (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D)) HU
    (ckv_le _ _ _ _ _ Hi (ckv_dshift _ _ _ _ K)) (csem_tm_le _ _ _ _ _ _ Hi (Ha1 dshift))
    (csem_tm_le _ _ _ _ _ _ Hi2 (csem_has_ty_dc_dsubst dshift _ _ _ _ Ha1 dshift)) (dvar 0)
    (E_hyp _ _ (in_eq _ _))).
Qed.

Theorem cgsem_idJ_pair phi Gamma PT cg kg A a0 a1 a p C c :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  cgsdata phi Gamma PT cg kg A a0 a1 a p -> ckv phi (PT :: Gamma) A A ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta (PT :: Gamma)) (tm_dsubst zeta a1)
     (ty_dsubst zeta A)) ->
  ckv phi (singleton A a1 :: PT :: Gamma) C C ->
  cgv_eq phi Gamma PT cg kg c c (ty_subst1 (pair a1 (trefl a1)) C) ->
  cgsem_tm_eq phi Gamma PT cg kg (idJ_pair A C c a p) (idJ_pair A C c a p)
    (ty_subst1 (pair a0 (idpair a p)) C).
Proof.
  intros HU D K Ha1 KC; exact (cgsem_idJ_pair_cong phi Gamma PT cg kg A A a0 a1 a0 a1 a a p p C C c c HU D D
    (cgsrel_refl _ _ _ _ _ _ _ _ _ _ D) (ckp_ckv _ _ _ _ HU K) Ha1 (ckp_ckv _ _ _ _ HU KC)).
Qed.
