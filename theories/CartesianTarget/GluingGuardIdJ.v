(** [idJ_pair] in the guarded gluing judgments of C5 (GluingGuard.v):
    [J] at a pair [(a0, (α, p))], the transport of its base along
    [scontr_path] from [(a1, refl a1)] to [(a0, (α, p))], glued from
    the pair's guarded data (GluingGuardSdata.v's [ggsdata]) by
    GluingGuardTransport.v's [ggsem_transport] ([ggsem_idJ_pair]). The
    path's start is glued by the unguarded rules ([gsem_trefl],
    [gsem_pair_refl]), its end by the guarded rule of pairs, and the
    base's tube by the path's constancy under [α], at every guarded
    instance ([scontr_path_at_cof]) and at every substitution of
    dimensions ([cgv_idJ_start]). Part (n5d5e4c4a) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemGuardIdJ.v
    ([cgsem_idJ_pair_cong]), restated over guarded glued
    substitutions, and TransportTyping.v ([has_ty_idJ_pair]) for the
    instance's equation under [α].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeSemGuardIdJ GluingIdPairRule NbeKanPair Presupposition
  GluingWeaken GluingGuardSigma GluingGuardIdPair NbeSemGuardId GluingPiSigma.
From Loquat.CartesianTarget Require Export GluingGuardTransport.
Import ListNotations.

(** * [(a1, refl a1)], unguarded *)

Lemma gsem_trefl phi Gamma A u : wf_ty phi Gamma A -> has_ty phi Gamma u A ->
  gsem_ty phi Gamma A -> gsem_tm phi Gamma u A -> gsem_tm phi Gamma (trefl u) (TId A u u).
Proof.
  intros WA Tu IA Iu; pose proof (has_ty_trefl _ _ _ _ WA Tu) as Tr.
  assert (Tp : forall psi, incl phi psi ->
    has_ty psi Gamma (plam (tm_dshift u)) (TPath (ty_dshift A) u u)).
  { intros psi Hi; pose proof (has_ty_incl _ _ _ _ _ Tu Hi) as Tu'.
    apply T_plam; [apply wf_ty_dshift, (wf_ty_incl _ _ _ _ WA Hi) | now apply has_ty_dshift | |];
      rewrite ty_dsubst1_shift, tm_dsubst1_shift; now apply Typing.E_refl. }
  unfold trefl; apply gsem_T_idpair; [exact (has_ty_wf_ty _ _ _ _ Tr) | apply Tp; now intros z Hz
    | apply Typing.E_refl, Tp; intros z Hz; now right | exact IA | exact Iu | exact Iu |].
  apply gsem_T_plam; [exact (wf_ty_dshift _ _ _ WA) | exact (has_ty_dshift _ _ _ _ Tu) | |
    | exact (gsem_ty_dshift _ _ _ WA IA) | exact (gsem_tm_dshift _ _ _ _ Tu Iu)];
    rewrite ty_dsubst1_shift, tm_dsubst1_shift; now apply Typing.E_refl.
Qed.

Lemma gsem_pair_refl phi Gamma A a1 : wf_ty phi Gamma (singleton A a1) -> has_ty phi Gamma a1 A ->
  gsem_ty phi Gamma A -> gsem_tm phi Gamma a1 A -> gsem_tm phi Gamma (pair a1 (trefl a1)) (singleton A a1).
Proof.
  intros HS Ta1 IA Ia1; destruct (wf_sigma_inv _ _ _ _ HS) as [WA WF].
  unfold singleton; apply gsem_T_pair; [exact WA | exact WF | exact Ta1 | | exact IA
    | exact (gsem_singleton_fam _ _ _ _ HS Ta1 IA Ia1) | exact Ia1 |];
    rewrite (singleton_fam_subst a1 A a1);
    [exact (has_ty_trefl _ _ _ _ WA Ta1) | exact (gsem_trefl _ _ _ _ WA Ta1 IA Ia1)].
Qed.

(** * [J] at a pair *)

Section IdJPair.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm) (C : ty) (b : tm).
Hypothesis D : ggsdata phi Gamma P c k A a0 a1 a p.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckv phi (P :: Gamma) A A.
Hypothesis Ha1 : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta (P :: Gamma)) (tm_dsubst zeta a1)
  (ty_dsubst zeta A).
Hypothesis HS : wf_ty phi (P :: Gamma) (singleton A a1).
Hypothesis KC : ckp phi (singleton A a1 :: P :: Gamma) C C.
Hypothesis WC : wf_ty phi (singleton A a1 :: P :: Gamma) C.
Hypothesis IC : gsem_ty phi (singleton A a1 :: P :: Gamma) C.
Hypothesis Ib : ggsem_tm phi Gamma P c k b (ty_subst1 (pair a1 (trefl a1)) C).
Hypothesis Vb : cgv_eq phi Gamma P c k b b (ty_subst1 (pair a1 (trefl a1)) C).

Local Notation S1 := (singleton A a1).
Local Notation u1 := (pair a1 (trefl a1)).
Local Notation q := (scontr_path A a p).
Local Notation phi1 := (cshift a :: cshift_ctx phi).

Lemma cof_le_phi1 : cof_le phi1 (cshift_ctx phi).
Proof. apply cof_le_tl. Qed.

(** [a1] at every substitution of dimensions, under [α] shifted. *)
Lemma csem_a1_phi1 zeta : csem_has_ty (map (csubst zeta) phi1) (dctx zeta (dshift_ctx (P :: Gamma)))
  (tm_dsubst zeta (tm_dshift a1)) (ty_dsubst zeta (ty_dshift A)).
Proof.
  exact (csem_tm_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta cof_le_phi1)
    (csem_has_ty_dc_dsubst dshift _ _ _ _ Ha1 zeta)).
Qed.

(** Under [α], at every substitution of dimensions, the path at the
    bound dimension is its start. *)
Lemma cgv_idJ_start zeta :
  cgsem_tm_eq (map (csubst zeta) phi1) (dctx zeta (dshift_ctx Gamma)) (ty_dsubst zeta (ty_dshift P))
    (csubst zeta (cshift c)) (tm_dsubst zeta (tm_dshift k))
    (tm_dsubst zeta (papp (tm_dshift q) (dvar 0))) (tm_dsubst zeta (tm_dshift u1))
    (ty_dsubst zeta (ty_dshift S1)).
Proof.
  pose proof D as (_ & _ & Dc & _).
  pose proof (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _
    (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ cof_le_phi1 (cgsdata_shift _ _ _ _ _ _ _ _ _ _ Dc))) as Dz.
  pose proof (ckv_dsubst _ zeta _ _ _ (ckv_le _ _ _ _ _ cof_le_phi1 (ckv_dshift _ _ _ _ K))) as Kz.
  change (tm_dshift q) with (tm_dsubst dshift q); change (tm_dshift u1) with (tm_dsubst dshift u1);
    change (ty_dshift S1) with (ty_dsubst dshift S1).
  cbn [tm_dsubst]; rewrite !tm_dsubst_scontr_path, !tm_dsubst_trefl, !ty_dsubst_singleton.
  exact (cgsem_scontr_path_cof _ _ _ _ _ _ _ _ _ _ Dz HU Kz (csem_a1_phi1 zeta)
    (csem_has_ty_dc_dsubst zeta _ _ _ _ csem_a1_phi1 dshift) _ (E_hyp _ _ (in_eq _ _))).
Qed.

(** The motive at the path's start and at the path at the bound
    dimension, under [α], at every substitution of dimensions. *)
Lemma cgv_idJ_tube_ty zeta :
  cgsem_ty_eq (map (csubst zeta) phi1) (dctx zeta (dshift_ctx Gamma)) (ty_dsubst zeta (ty_dshift P))
    (csubst zeta (cshift c)) (tm_dsubst zeta (tm_dshift k))
    (ty_dsubst zeta (ty_dshift (ty_subst1 u1 C)))
    (ty_dsubst zeta (ty_subst1 (papp (tm_dshift q) (dvar 0)) (ty_dshift C))).
Proof.
  change (ty_dshift (ty_subst1 u1 C)) with (ty_dsubst dshift (ty_subst1 u1 C)).
  rewrite !ty_dsubst_subst1.
  assert (HC : csem_ty_eq (map (csubst zeta) phi1) (dctx zeta (dshift_ctx (S1 :: P :: Gamma)))
    (ty_dsubst zeta (ty_dshift C)) (ty_dsubst zeta (ty_dshift C))).
  { exact (csem_ty_le _ _ _ _ _ (cof_le_csubst _ _ zeta cof_le_phi1)
      (ckp_eq _ _ _ _ (ckp_dsubst zeta _ _ _ _ (ckp_dshift _ _ _ _ KC)))). }
  exact (cgsem_ty_subst1 _ _ _ _ _ _ _ _ _ _ HC (cgsem_tm_sym _ _ _ _ _ _ _ _ (cgv_idJ_start zeta))).
Qed.

(** The base, shifted under [α], at the motive at the path at the
    bound dimension, at every substitution of dimensions. *)
Lemma cgv_idJ_tube : cgv_eq phi1 (dshift_ctx Gamma) (ty_dshift P) (cshift c) (tm_dshift k)
  (tm_dshift b) (tm_dshift b) (ty_subst1 (papp (tm_dshift q) (dvar 0)) (ty_dshift C)).
Proof.
  intros zeta.
  pose proof (cgv_le _ _ _ _ _ _ _ _ _ cof_le_phi1 (cgv_dsubst dshift _ _ _ _ _ _ _ _ Vb) zeta) as H.
  exact (cgsem_tm_conv _ _ _ _ _ _ _ _ _ H (cgv_idJ_tube_ty zeta)).
Qed.

(** At each guarded instance, under [α], the path at the bound
    dimension is its start. *)
Lemma ggtm_idJ_start Delta tau rho delta : ggenv phi Gamma P c k Delta tau rho delta ->
  tm_eq [cshift (csubst delta a)] (dshift_ctx Delta)
    (papp (tm_dshift (tm_subst tau (tm_dsubst delta q))) (dvar 0))
    (tm_dshift (tm_subst tau (tm_dsubst delta u1))) (ty_dshift (ty_subst tau (ty_dsubst delta S1))).
Proof.
  intros Hg; pose proof (ggsdata_inst _ _ _ _ _ _ _ _ _ _ D _ _ _ _ Hg) as Ds.
  pose proof (genv_wf_ty _ _ _ _ _ _ (proj1 Hg) _ HS) as HSi; rewrite ty_inst_singleton in HSi.
  assert (D1 : sdata [csubst delta a] Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta a0)) (tm_subst tau (tm_dsubst delta a1)) (csubst delta a)
    (tm_subst tau (tm_dsubst delta p))) by (apply (sdata_incl _ _ _ _ _ _ _ _ Ds); intros z Hz; destruct Hz).
  pose proof (sdata_shift _ _ _ _ _ _ _ D1) as D2.
  assert (HS2 : wf_ty [cshift (csubst delta a)] (dshift_ctx Delta)
    (singleton (ty_dshift (ty_subst tau (ty_dsubst delta A))) (tm_dshift (tm_subst tau (tm_dsubst delta a1))))).
  { pose proof (wf_ty_dshift _ _ _ (wf_ty_cof_cons _ (csubst delta a) _ _ HSi)) as H.
    change (ty_dshift ?X) with (ty_dsubst dshift X) in H; rewrite ty_dsubst_singleton in H; exact H. }
  pose proof (scontr_path_at_cof _ _ _ _ _ _ _ (dvar 0) D2 HS2 (E_hyp _ _ (in_eq _ _))) as E.
  rewrite ty_inst_singleton, tm_dsubst_scontr_path, tm_subst_scontr_path.
  cbn [tm_dsubst tm_subst]; rewrite tm_dsubst_trefl, tm_subst_trefl.
  change (tm_dshift (scontr_path ?X ?Y ?Z)) with (tm_dsubst dshift (scontr_path X Y Z));
    rewrite tm_dsubst_scontr_path.
  change (tm_dshift (pair ?X (trefl ?Y))) with (pair (tm_dshift X) (tm_dsubst dshift (trefl Y)));
    rewrite tm_dsubst_trefl.
  change (ty_dshift (singleton ?X ?Y)) with (ty_dsubst dshift (singleton X Y)); rewrite ty_dsubst_singleton.
  exact E.
Qed.

(** [J] at the pair, glued at the motive at the pair. *)
Theorem ggsem_idJ_pair : ggsem_tm phi Gamma P c k (idJ_pair A C b a p) (ty_subst1 (pair a0 (idpair a p)) C).
Proof.
  pose proof D as ((WA & T0 & T1) & (IA & I0 & I1) & Dc & Ip & Ep).
  pose proof Dc as (V0 & V1 & Vp & Vpa).
  pose proof (wf_ty_wf_ctx _ _ _ HS) as HG.
  assert (IS : gsem_ty phi (P :: Gamma) S1)
    by exact (gsem_W_sigma _ _ _ _ HS IA (gsem_singleton_fam _ _ _ _ HS T1 IA I1)).
  assert (HIz : forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P)
    (csubst zeta c) (tm_dsubst zeta k) (ty_dsubst zeta (TId A a0 a1)) (ty_dsubst zeta (TId A a0 a1))).
  { intros zeta; pose proof (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _ Dc) as Dz.
    exact (cgsem_ty_id _ _ _ _ _ _ _ _ _ _ _ (cgsdata_ty _ _ _ _ _ _ _ _ _ _ Dz)
      (cgv_at _ _ _ _ _ _ _ _ (proj1 Dz)) (cgv_at _ _ _ _ _ _ _ _ (proj1 (proj2 Dz)))). }
  assert (Iv : ggsem_tm phi Gamma P c k (pair a0 (idpair a p)) S1).
  { apply ggsem_T_pair_singleton; [exact HS | exact T1 | exact (cgv_at _ _ _ _ _ _ _ _ V0) | | exact IA
      | exact I1 | | exact (ggsem_tm_of _ _ _ _ _ _ _ I0) |].
    - apply cgsem_idpair; [exact (cgsem_ty_id _ _ _ _ _ _ _ _ _ _ _ (cgsdata_ty _ _ _ _ _ _ _ _ _ _ Dc)
        (cgv_at _ _ _ _ _ _ _ _ V0) (cgv_at _ _ _ _ _ _ _ _ V1)) | split; apply E_hyp; now left
        | exact (cgv_at _ _ _ _ _ _ _ _ Vp) | exact (cgv_at _ _ _ _ _ _ _ _ Vpa)].
    - apply ggsem_W_id; [exact WA | exact HIz | exact (fun zeta => proj1 (Vp zeta)) | exact IA | exact V0
        | exact V1 | exact (ggsem_tm_of _ _ _ _ _ _ _ I0) | exact (ggsem_tm_of _ _ _ _ _ _ _ I1)].
    - apply ggsem_T_idpair; [exact WA | exact HIz | exact (fun zeta => proj1 (Vp zeta))
        | exact (cgv_at _ _ _ _ _ _ _ _ Vp) | exact IA | exact V0 | exact V1
        | exact (ggsem_tm_of _ _ _ _ _ _ _ I0) | exact (ggsem_tm_of _ _ _ _ _ _ _ I1) | exact Ip | exact Ep]. }
  assert (It : ggsem_tm phi1 (dshift_ctx Gamma) (ty_dshift P) (cshift c) (tm_dshift k)
    (tm_dshift b) (ty_subst1 (papp (tm_dshift q) (dvar 0)) (ty_dshift C))).
  { pose proof (cgv_idJ_tube_ty dvar) as E0.
    rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id,
      csubst_id, !tm_dsubst_id, !ty_dsubst_id in E0.
    pose proof (wf_ty_wf_ctx _ _ _ (wf_ty_dshift _ _ _ HS)) as HG1.
    refine (ggsem_tm_conv _ _ _ _ _ _ _ _ E0 (cgv_at _ _ _ _ _ _ _ _ cgv_idJ_tube) _).
    exact (ggsem_tm_le _ _ _ _ _ _ _ _ cof_le_phi1 HG1
      (ggsem_tm_dshift _ _ _ _ _ _ _ HG (cgv_at _ _ _ _ _ _ _ _ Vb) Ib)). }
  unfold idJ_pair.
  exact (ggsem_transport phi Gamma P c k S1 C a q u1 (pair a0 (idpair a p)) b HU (ckp_dshift _ _ _ _ KC)
    HS WC IS IC (cgv_scontr_path _ _ _ _ _ _ _ _ _ _ D HU K Ha1)
    (ggsem_scontr_path _ _ _ _ _ _ _ _ _ _ D HU K Ha1 HS)
    (ggsem_tm_of _ _ _ _ _ _ _ (gsem_pair_refl _ _ _ _ HS T1 IA I1)) Iv ggtm_idJ_start It cgv_idJ_tube Ib Vb).
Qed.

End IdJPair.
