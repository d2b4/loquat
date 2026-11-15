(** [transport] in the guarded judgments of C5's completeness model
    (NbeSemGuard.v): [transport] at a guarded path, congruent in its
    motive, cofibration, path and base ([cgsem_transport_cong]), with
    its tube judged under the dimension binder; its line, the motive's
    instance at the path, is Kan at guarded substitutions by
    NbeSemGuardLine.v's [cgkan_line_subst1]. In [idJ_pair] the path is
    [scontr_path], typed only through the guard (TransportTyping.v's
    [has_ty_idJ_pair]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's TransportTyping.v
    ([has_ty_transport]), restated over guarded substitutions with
    NbeSemGuardCom.v's rules of composition.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeKanLineAll NbePathEnds NbeSemGuardSigma TransportTyping NbeKanPair.
From Loquat.CartesianTarget Require Export NbeSemGuardCom.

(** * Transport *)

(** [transport] at a guarded path from [u] to [v], congruent in its
    motive, cofibration, path and base, its motive judged over every
    related substitution. *)
Theorem cgsem_transport_cong phi Gamma PT cg kg S C C' a a' q q' u v b b' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckp (cshift_ctx phi) (dshift_ctx (S :: PT :: Gamma)) (ty_dshift C) (ty_dshift C') ->
  csem_wf_ty phi (S :: PT :: Gamma) C ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cgsem_tm_eq phi Gamma PT cg kg q q (TPath (ty_dshift S) u v) ->
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (papp (tm_dshift q) (dvar 0)) (papp (tm_dshift q') (dvar 0)) (ty_dshift S) ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) (tm_dshift b) (tm_dshift b') (ty_subst1 (papp (tm_dshift q) (dvar 0)) (ty_dshift C)) ->
  cgsem_tm_eq phi Gamma PT cg kg b b' (ty_subst1 u C) ->
  cgsem_tm_eq phi Gamma PT cg kg (transport C a q b) (transport C' a' q' b') (ty_subst1 v C).
Proof.
  intros HU K HC Ha Ha' Hq Hw Ht Hb.
  destruct (ckp_eq _ _ _ _ K) as (_ & l & HCl).
  pose proof (cgsem_papp_end false _ _ _ _ _ _ _ _ _ Hq) as H0.
  pose proof (cgsem_papp_end true _ _ _ _ _ _ _ _ _ Hq) as H1.
  cbn [dend tend] in H0, H1; rewrite ty_dsubst1_shift in H0, H1.
  assert (Hb0 : cgsem_tm_eq phi Gamma PT cg kg b b' (ty_subst1 (papp q d0) C)).
  { exact (cgsem_tm_conv _ _ _ _ _ _ _ _ _ Hb
      (cgsem_ty_subst1 _ _ _ _ _ _ _ _ _ _ HC (cgsem_tm_sym _ _ _ _ _ _ _ _ H0))). }
  pose proof (cgsem_tm_trans _ _ _ _ _ _ _ _ _ Hb0 (cgsem_tm_sym _ _ _ _ _ _ _ _ Hb0)) as Hbb.
  refine (cgsem_tm_conv _ _ _ _ _ _ _ _ _ _ (cgsem_ty_subst1 _ _ _ _ _ _ _ _ _ _ HC H1)).
  rewrite <- ty_dsubst1_transport_line; unfold transport.
  apply (cgsem_com_line _ _ _ _ _ l);
    [exact (cgline_lvl_subst1 _ _ _ _ _ _ _ _ _ _ _ HCl Hw)
    | exact (cgkan_line_subst1 _ _ _ _ _ _ _ _ _ _ _ (ckan_line_ckp _ _ l _ _ K) Hw)
    | | apply E_refl | apply E_refl | exact Ha | exact Ha'
    | exact Ht | rewrite ty_dsubst1_transport_line; exact Hb0].
  rewrite tm_dsubst1_shift, ty_dsubst1_transport_line.
  refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ Hbb); intros z Hz; apply E_hyp; now right.
Qed.

(** [transport] at a guarded path from [u] to [v], its motive judged
    over every related substitution. *)
Theorem cgsem_transport phi Gamma PT cg kg S C a q u v b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx (S :: PT :: Gamma)) (ty_dshift C) (ty_dshift C) ->
  csem_wf_ty phi (S :: PT :: Gamma) C ->
  cgsem_tm_eq phi Gamma PT cg kg q q (TPath (ty_dshift S) u v) ->
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (papp (tm_dshift q) (dvar 0)) (papp (tm_dshift q) (dvar 0)) (ty_dshift S) ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) (tm_dshift b) (tm_dshift b) (ty_subst1 (papp (tm_dshift q) (dvar 0)) (ty_dshift C)) ->
  cgsem_tm_eq phi Gamma PT cg kg b b (ty_subst1 u C) ->
  cgsem_tm_eq phi Gamma PT cg kg (transport C a q b) (transport C a q b) (ty_subst1 v C).
Proof.
  intros HU K HC; apply (cgsem_transport_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HU (ckp_ckv _ _ _ _ HU K) HC);
    apply E_hyp; left; reflexivity.
Qed.
