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

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenTerms, CartesianCircle.OpenKanGlue,
    CartesianCircle.KanTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenTerms OpenKanGlue.
From Loquat.CartesianCircle Require Import KanTyping.
Import ListNotations.

(** * Π and Σ *)

Lemma ofund_tm_lam phi Gamma A B t :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  ofund_ty phi Gamma A -> ofund_tm phi (A :: Gamma) t B ->
  ofund_tm phi Gamma (lam t) (TPi A B).
Proof.
  intros HA Ht IHA IHt rho tau Delta Hs Hos.
  pose proof (has_ty_wf_ty _ _ _ _ Ht) as HB.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ (T_lam _ _ _ _ _ HA Ht))
    as Hl.
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hl |- *.
  split.
  { apply ocompty_pi; split; [exact (proj1 Hos) | split; [exact (has_ty_wf_ty _ _ _ _ Hl) |]].
    exact (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA
             (fun rho tau Delta Hs Hos => proj1 (IHt rho tau Delta Hs Hos)) Hs Hos). }
  apply ocomp_pi; split; [exact Hl |]; intros rho' xi Delta' Hxi HD a Ha.
  pose proof (osub_stage _ _ _ _ _ _ _ Hos Hxi HD) as Hos'.
  pose proof (sat_comp _ rho' _ Hs) as Hs'.
  cbn [tm_dsubst tm_ren]; rewrite ty_stage_up, tm_stage_up, ty_subst1_up.
  rewrite ty_stage in Ha.
  destruct (IHt _ _ _ Hs' (osub_scons _ _ _ _ _ Hos' Ha)) as [HT Hb].
  pose proof (wf_ty_os _ _ _ _ _ Hs' (osub_ok _ _ _ Hos') HD _ HA) as HA'.
  pose proof (has_ty_os phi (A :: Gamma) _ _ _ Hs' (subst_ok_up _ _ _ _ _ (osub_ok _ _ _ Hos')
                (C_cons _ _ _ HD HA')) (C_cons _ _ _ HD HA') _ _ Ht) as Ht'.
  pose proof (E_app_beta _ _ _ _ _ _ HA' Ht' (ocomp_typed _ _ _ Ha)) as Hbeta.
  rewrite tm_subst1_up, ty_subst1_up in Hbeta.
  apply ocomp_tm_eq with (tm_subst (scons a (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
                            (tm_dsubst (fun m => dsubst rho' (rho m)) t));
    [exact HT | exact Hb | apply E_sym, Hbeta | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hbeta))].
Qed.

Lemma ofund_tm_app phi Gamma A B t u :
  ofund_tm phi Gamma t (TPi A B) -> ofund_tm phi Gamma u A ->
  ofund_tm phi Gamma (app t u) (ty_subst1 u B).
Proof.
  intros IHt IHu rho tau Delta Hs Hos.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht']; destruct (IHu rho tau Delta Hs Hos) as [_ Hu'].
  cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
  rewrite ty_dsubst_subst1, ty_subst_subst1.
  apply ocompty_pi in HT as (_ & _ & Hf).
  destruct (ocompfam_here _ _ _ Hf (proj1 Hos)) as [_ Hf'].
  split; [exact (Hf' _ Hu') | exact (ocomp_app_here _ _ _ _ _ (proj1 Hos) Ht' Hu')].
Qed.

Lemma ofund_tm_pair phi Gamma A B u v :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
  ofund_tm phi Gamma u A -> ofund_tm phi Gamma v (ty_subst1 u B) ->
  ofund_tm phi Gamma (pair u v) (TSigma A B).
Proof.
  intros HA HB Hu Hv IHA IHB IHu IHv rho tau Delta Hs Hos.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _
                (T_pair _ _ _ _ _ _ HA HB Hu Hv)) as Hp.
  pose proof (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos) as Hf.
  pose proof (proj2 (IHu rho tau Delta Hs Hos)) as Hu'.
  pose proof (proj2 (IHv rho tau Delta Hs Hos)) as Hv'.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv'.
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hp |- *.
  assert (HT : ocompty Delta (TSigma (ty_subst tau (ty_dsubst rho A))
                                (ty_subst (up tau) (ty_dsubst rho B)))).
  { apply ocompty_sigma; split; [exact (proj1 Hos) | split; [exact (has_ty_wf_ty _ _ _ _ Hp) | exact Hf]]. }
  split; [exact HT | exact (ocomp_pair _ _ _ _ _ HT Hu' Hv')].
Qed.

Lemma ofund_tm_fst phi Gamma A B t :
  ofund_tm phi Gamma t (TSigma A B) -> ofund_tm phi Gamma (fst t) A.
Proof.
  intros IHt rho tau Delta Hs Hos.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
  cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
  apply ocompty_sigma in HT as (_ & _ & Hf).
  split; [exact (proj1 (ocompfam_here _ _ _ Hf (proj1 Hos))) | exact (proj1 (ocomp_proj _ _ _ _ Ht'))].
Qed.

Lemma ofund_tm_snd phi Gamma A B t :
  ofund_tm phi Gamma t (TSigma A B) -> ofund_tm phi Gamma (snd t) (ty_subst1 (fst t) B).
Proof.
  intros IHt rho tau Delta Hs Hos.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
  cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
  rewrite ty_dsubst_subst1, ty_subst_subst1; cbn [tm_dsubst tm_subst].
  apply ocompty_sigma in HT as (_ & _ & Hf).
  destruct (ocomp_proj _ _ _ _ Ht') as [H1 H2].
  split; [exact (proj2 (ocompfam_here _ _ _ Hf (proj1 Hos)) _ H1) | exact H2].
Qed.

(** * Paths *)

Lemma ofund_tm_plam phi Gamma A t a0 a1 :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  ofund_tm (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  ofund_tm phi Gamma (plam t) (TPath A a0 a1).
Proof.
  intros Ht H0 H1 IHt rho tau Delta Hs Hos.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _
                (T_plam _ _ _ _ _ _ Ht H0 H1)) as Hp.
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hp |- *.
  apply (ocomp_plam _ _ _ _ _ (proj1 Hos) Hp); intros rho' r.
  destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
  destruct (IHt _ _ _ Hs' Hos') as [HT Hb].
  rewrite <- ty_binder_inst in HT, Hb; rewrite <- tm_binder_inst in Hb.
  split; [exact HT | exact Hb].
Qed.

Lemma ofund_tm_papp phi Gamma A a0 a1 t r :
  ofund_tm phi Gamma t (TPath A a0 a1) -> ofund_tm phi Gamma (papp t r) (ty_dsubst1 r A).
Proof.
  intros IHt rho tau Delta Hs Hos.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht']; cbn [ty_dsubst ty_subst] in HT, Ht'.
  apply ocompty_path in HT as (_ & _ & HL & _); rewrite ocomp_path in Ht'.
  destruct Ht' as [_ Ht']; specialize (Ht' dvar (dsubst rho r)); specialize (HL dvar (dsubst rho r)).
  rewrite dctx_id, tm_dsubst_id in Ht'; rewrite dctx_id in HL.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1; cbn [tm_dsubst tm_subst].
  split; [exact HL | exact Ht'].
Qed.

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
Proof.
  intros HA Ht Hb Htb IHA IHt IHb rho tau Delta Hs Hos.
  pose proof (kan_ok_subst _ _ _ _ _ _ _ _ _
    (kan_ok_inst_ctx phi Gamma A r r' a t b rho (conj HA (conj Ht (conj Hb Htb))) Hs)
    (osub_ok _ _ _ Hos) (proj1 Hos)) as HK.
  pose proof (osub_dlift _ _ _ Hos) as Hos'; rewrite dshift_ctx_dsubst in Hos'.
  pose proof (IHA _ _ _ (sat_up _ _ Hs) Hos') as HL.
  cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
  split.
  { pose proof (ocompty_dsubst (dscons (dsubst rho r') dvar) _ _ HL) as H.
    rewrite dshift_ctx_dsubst1 in H; exact H. }
  apply ocomp_com; [exact (proj1 Hos) | exact HK | exact HL | | ].
  - intros theta Hth.
    rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
    apply IHt.
    + apply sat_cons; [exact (sat_comp _ _ _ (sat_up _ _ Hs)) |].
      rewrite <- csubst_comp, csubst_up_shift; exact Hth.
    + rewrite <- dctx_comp; exact (osub_dsubst theta _ _ _ Hos').
  - pose proof (proj2 (IHb rho tau Delta Hs Hos)) as H.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H; exact H.
Qed.

(** * Examples *)

(** [λ x. x] is computable at [bool → bool] under no hypotheses. *)
Example ofund_tm_id_bool : ofund_tm [] [] (lam (var 0)) (TPi TBool TBool).
Proof.
  assert (HB : wf_ty [] [] TBool) by apply W_bool, C_nil.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | exact HB]).
  apply ofund_tm_lam; [exact HB | apply T_var; [exact HG | constructor] | apply ofund_ty_bool |].
  apply ofund_tm_var; [constructor | apply ofund_ty_bool].
Qed.
