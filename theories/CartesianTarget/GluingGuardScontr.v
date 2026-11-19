(** The paper's singleton contractibility in the guarded gluing
    judgments of C5 (GluingGuard.v): from the data of a pair
    (GluingGuardSdata.v's [ggsdata]), the path of [sgen_line] at [r]
    ([ggsem_sgen_plam]), the pair at [r] in the singleton type
    ([ggsem_sgen_pair]), and [scontr_path] from [(a1, refl)] to
    [(a0, (α, p))] ([ggsem_scontr_path]), each by the guarded rule of
    its former. Part (n5d5e4c3g3) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemGuardScontr.v, restated
    over guarded glued substitutions; the ends at each instance by
    ScontrTyping.v's [sgen_pair_end0] and [sgen_pair_end1].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingGuardSigma GluingGuardIdPair ScontrTyping NbeSemGuardIdJ
  GluingWeaken GluingPiSigma NbePathEnds.
From Loquat.CartesianTarget Require Export GluingGuardSgen.

(** * Instances of the pair's parts *)

Lemma tm_dsubst_plam_line zeta A r a p :
  tm_dsubst zeta (plam (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p)))
  = plam (sgen_line (ty_dshift (ty_dsubst zeta A)) (dshift_dim (dsubst zeta r)) (dvar 0)
      (cshift (csubst zeta a)) (tm_dshift (tm_dsubst zeta p))).
Proof.
  cbn [tm_dsubst]; rewrite tm_dsubst_sgen_line, ty_dsubst_up_shift, tm_dsubst_up_shift, csubst_up_shift.
  destruct r; reflexivity.
Qed.

Lemma tm_inst_plam_line tau delta A r a p :
  tm_subst tau (tm_dsubst delta (plam (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p))))
  = plam (sgen_line (ty_dshift (ty_subst tau (ty_dsubst delta A))) (dshift_dim (dsubst delta r)) (dvar 0)
      (cshift (csubst delta a)) (tm_dshift (tm_subst tau (tm_dsubst delta p)))).
Proof.
  rewrite tm_dsubst_plam_line; cbn [tm_subst]; rewrite tm_subst_sgen_line, ty_subst_dshift, tm_subst_dshift.
  reflexivity.
Qed.

Lemma tm_inst_sgen_pair tau delta A r a p :
  tm_subst tau (tm_dsubst delta (pair (sgen_line A r d0 a p)
    (idpair (cor (ceq r d0) a) (plam (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p))))))
  = pair (sgen_line (ty_subst tau (ty_dsubst delta A)) (dsubst delta r) d0 (csubst delta a)
      (tm_subst tau (tm_dsubst delta p)))
    (idpair (cor (ceq (dsubst delta r) d0) (csubst delta a))
      (plam (sgen_line (ty_dshift (ty_subst tau (ty_dsubst delta A))) (dshift_dim (dsubst delta r)) (dvar 0)
        (cshift (csubst delta a)) (tm_dshift (tm_subst tau (tm_dsubst delta p)))))).
Proof.
  pose proof (tm_inst_plam_line tau delta A r a p) as E.
  cbn [tm_dsubst tm_subst] in E |- *; rewrite E, tm_dsubst_sgen_line, tm_subst_sgen_line; reflexivity.
Qed.

Lemma ty_inst_singleton tau delta A a1 :
  ty_subst tau (ty_dsubst delta (singleton A a1))
  = singleton (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta a1)).
Proof. now rewrite ty_dsubst_singleton, ty_subst_singleton. Qed.

(** * The pair at [r] *)

Section Pair.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : ggsdata phi Gamma P c k A a0 a1 a p.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckv phi (P :: Gamma) A A.
Hypothesis HS : wf_ty phi (P :: Gamma) (singleton A a1).

Local Notation line r := (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p)).
Local Notation u r := (sgen_line A r d0 a p).
Local Notation Dz zeta := (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 D)))).
Local Notation Kz zeta := (ckv_dsubst A zeta _ _ _ K).

(** [sgen_line] at [0] and its path at every substitution of
    dimensions. *)
Lemma cgv_sgen_u r : cgv_eq phi Gamma P c k (u r) (u r) A.
Proof.
  intros zeta; rewrite tm_dsubst_sgen_line.
  exact (cgsem_sgen_line _ _ _ _ _ _ _ _ _ _ (Dz zeta) HU (Kz zeta) (dsubst zeta r) d0).
Qed.

Lemma cgv_sgen_plam r :
  cgv_eq phi Gamma P c k (plam (line r)) (plam (line r)) (TPath (ty_dshift A) (u r) a1).
Proof.
  intros zeta; rewrite tm_dsubst_plam_line; cbn [ty_dsubst]; rewrite ty_dsubst_up_shift, tm_dsubst_sgen_line.
  exact (cgsem_sgen_plam _ _ _ _ _ _ _ _ _ _ (Dz zeta) HU (Kz zeta) (dsubst zeta r)).
Qed.

Lemma cgv_sgen_tid r : forall zeta,
  cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta c) (tm_dsubst zeta k)
    (ty_dsubst zeta (TId A (u r) a1)) (ty_dsubst zeta (TId A (u r) a1)).
Proof.
  intros zeta; cbn [ty_dsubst]; rewrite tm_dsubst_sgen_line.
  exact (cgsem_sgen_tid _ _ _ _ _ _ _ _ _ _ (Dz zeta) HU (Kz zeta) (dsubst zeta r)).
Qed.

Theorem ggsem_sgen_plam r : ggsem_tm phi Gamma P c k (plam (line r)) (TPath (ty_dshift A) (u r) a1).
Proof.
  pose proof D as (_ & _ & Dc & _).
  pose proof (ggsdata_shift _ _ _ _ _ _ _ _ _ _ D) as D1; pose proof (ckv_dshift _ _ _ _ K) as K1.
  apply ggsem_T_plam.
  - exact (fun zeta => proj1 (cgv_sgen_plam r zeta)).
  - intros b; rewrite ty_dsubst1_shift; destruct b; [exact (proj1 (proj2 Dc)) | exact (cgv_sgen_u r)].
  - exact (cgsem_sgen_line _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 D1))) HU K1 (dshift_dim r) (dvar 0)).
  - intros b; rewrite tm_dsubst1_sgen_line_x, ty_dsubst1_shift; destruct b.
    + exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_sgen_line_y1 _ _ _ _ _ _ _ _ _ _ Dc HU K r)
        (cgsdata_end1 _ _ _ _ _ _ _ _ _ _ Dc)).
    + exact (cgsem_sgen_line _ _ _ _ _ _ _ _ _ _ Dc HU K r d0).
  - intros b Delta tau rho delta Hg; rewrite tm_dsubst1_sgen_line_x, ty_dsubst1_shift.
    pose proof (ggsdata_inst _ _ _ _ _ _ _ _ _ _ D _ _ _ _ Hg) as Ds.
    rewrite tm_dsubst_sgen_line, tm_subst_sgen_line; destruct b; cbn [tend dend dsubst].
    + exact (E_trans _ _ _ _ _ _ (sgen_line_y1 _ _ _ _ _ _ _ _ Ds) (sdata_end1 _ _ _ _ _ _ _ Ds)).
    + rewrite tm_dsubst_sgen_line, tm_subst_sgen_line.
      exact (Typing.E_refl _ _ _ _ (sgen_line_typed _ _ _ _ _ _ _ _ _ Ds)).
  - exact (ggsem_ty_of _ _ _ _ _ _ (proj1 (proj1 (proj2 D1)))).
  - exact (ggsem_sgen_line _ _ _ _ _ _ _ _ _ _ D1 HU K1 (dshift_dim r) (dvar 0)).
Qed.

Theorem ggsem_sgen_second r :
  ggsem_tm phi Gamma P c k (idpair (cor (ceq r d0) a) (plam (line r))) (TId A (u r) a1).
Proof.
  pose proof D as ((WA & _) & (IA & _ & I1) & Dc & _).
  apply ggsem_T_idpair.
  - exact WA.
  - exact (cgv_sgen_tid r).
  - exact (fun zeta => proj1 (cgv_sgen_plam r zeta)).
  - exact (cgsem_sgen_plam _ _ _ _ _ _ _ _ _ _ Dc HU K r).
  - exact IA.
  - exact (cgv_sgen_u r).
  - exact (proj1 (proj2 Dc)).
  - exact (ggsem_sgen_line _ _ _ _ _ _ _ _ _ _ D HU K r d0).
  - exact (ggsem_tm_of _ _ _ _ _ _ _ I1).
  - exact (ggsem_sgen_plam r).
  - intros Delta tau rho delta Hg.
    pose proof (ggsdata_inst _ _ _ _ _ _ _ _ _ _ D _ _ _ _ Hg) as Ds.
    pose proof (sgen_second_eq _ _ _ _ _ _ _ (dsubst delta r) Ds) as E.
    rewrite tm_inst_plam_line, tm_inst_plam_shift, ty_inst_path, !tm_dsubst_sgen_line, !tm_subst_sgen_line.
    exact E.
Qed.

Lemma ggsem_sgen_tid r : ggsem_ty phi Gamma P c k (TId A (u r) a1).
Proof.
  pose proof D as ((WA & _) & (IA & _ & I1) & Dc & _).
  apply ggsem_W_id; [exact WA | exact (cgv_sgen_tid r) | exact (fun zeta => proj1 (cgv_sgen_plam r zeta))
    | exact IA | exact (cgv_sgen_u r) | exact (proj1 (proj2 Dc))
    | exact (ggsem_sgen_line _ _ _ _ _ _ _ _ _ _ D HU K r d0) | exact (ggsem_tm_of _ _ _ _ _ _ _ I1)].
Qed.

Theorem ggsem_sgen_pair r :
  ggsem_tm phi Gamma P c k (pair (u r) (idpair (cor (ceq r d0) a) (plam (line r)))) (singleton A a1).
Proof.
  pose proof D as ((_ & _ & T1) & (IA & _ & I1) & Dc & _).
  apply ggsem_T_pair_singleton; [exact HS | exact T1 | exact (cgsem_sgen_line _ _ _ _ _ _ _ _ _ _ Dc HU K r d0)
    | exact (cgsem_sgen_second _ _ _ _ _ _ _ _ _ _ Dc HU K r) | exact IA | exact I1 | exact (ggsem_sgen_tid r)
    | exact (ggsem_sgen_line _ _ _ _ _ _ _ _ _ _ D HU K r d0) | exact (ggsem_sgen_second r)].
Qed.

End Pair.

(** * The path in the singleton type *)

Section Path.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : ggsdata phi Gamma P c k A a0 a1 a p.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckv phi (P :: Gamma) A A.
Hypothesis Ha1 : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta (P :: Gamma)) (tm_dsubst zeta a1)
  (ty_dsubst zeta A).
Hypothesis HS : wf_ty phi (P :: Gamma) (singleton A a1).

Local Notation S1 := (singleton A a1).
Local Notation Dz zeta := (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 D)))).
Local Notation Kz zeta := (ckv_dsubst A zeta _ _ _ K).

Lemma csem_a1_at : csem_has_ty phi (P :: Gamma) a1 A.
Proof.
  pose proof (Ha1 dvar) as H.
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id,
    tm_dsubst_id, ty_dsubst_id in H.
  exact H.
Qed.

Lemma cgv_scontr_path :
  cgv_eq phi Gamma P c k (scontr_path A a p) (scontr_path A a p)
    (TPath (ty_dshift S1) (pair a1 (trefl a1)) (pair a0 (idpair a p))).
Proof.
  intros zeta; rewrite !tm_dsubst_scontr_path; cbn [ty_dsubst tm_dsubst].
  rewrite ty_dsubst_up_shift, ty_dsubst_singleton, tm_dsubst_trefl.
  exact (cgsem_scontr_path _ _ _ _ _ _ _ _ _ _ (Dz zeta) HU (Kz zeta) (Ha1 zeta)
    (csem_has_ty_dc_dsubst zeta _ _ _ _ Ha1 dshift)).
Qed.

(** The ends of [scontr_path] at every substitution of dimensions. *)
Lemma cgv_scontr_ends b :
  cgv_eq phi Gamma P c k (tend b (pair a1 (trefl a1)) (pair a0 (idpair a p)))
    (tend b (pair a1 (trefl a1)) (pair a0 (idpair a p))) S1.
Proof.
  intros zeta; rewrite ty_dsubst_singleton; destruct b; cbn [tend tm_dsubst].
  - pose proof (cgsem_sgen_pair_one _ _ _ _ _ _ _ _ _ _ (Dz zeta) HU (Kz zeta) (Ha1 zeta)) as H.
    exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_tm_sym _ _ _ _ _ _ _ _ H) H).
  - rewrite tm_dsubst_trefl.
    pose proof (cgsem_sgen_pair_refl _ _ _ _ _ _ _ _ _ _ (Dz zeta) HU (Kz zeta) d0 (Ha1 zeta)
      (E_or_l _ _ _ (CartesianInterval_Conj.Entailment.E_refl _ _))) as H.
    exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_tm_sym _ _ _ _ _ _ _ _ H) H).
Qed.

Theorem ggsem_scontr_path :
  ggsem_tm phi Gamma P c k (scontr_path A a p)
    (TPath (ty_dshift S1) (pair a1 (trefl a1)) (pair a0 (idpair a p))).
Proof.
  pose proof D as ((_ & _ & T1) & (IA & _ & I1) & Dc & _).
  pose proof (ggsdata_shift _ _ _ _ _ _ _ _ _ _ D) as D1; pose proof (ckv_dshift _ _ _ _ K) as K1.
  pose proof csem_a1_at as Ha1p.
  assert (IS : gsem_ty phi (P :: Gamma) S1)
    by exact (gsem_W_sigma _ _ _ _ HS IA (gsem_singleton_fam _ _ _ _ HS T1 IA I1)).
  assert (HS1 : wf_ty (cshift_ctx phi) (dshift_ctx (P :: Gamma)) (singleton (ty_dshift A) (tm_dshift a1))).
  { pose proof (wf_ty_dshift _ _ _ HS) as H.
    change (ty_dshift S1) with (ty_dsubst dshift S1) in H; rewrite ty_dsubst_singleton in H; exact H. }
  unfold scontr_path; apply ggsem_T_plam.
  - exact (fun zeta => proj1 (cgv_scontr_path zeta)).
  - intros b; rewrite ty_dsubst1_shift; exact (cgv_scontr_ends b).
  - exact (cgsem_scontr_body _ _ _ _ _ _ _ _ _ _ Dc HU K (Ha1 dshift)).
  - intros b; rewrite ty_dsubst1_shift, tm_dsubst1_pair, tm_dsubst1_scontr_second, tm_dsubst1_scontr_line,
      tm_dsubst1_sgen_first; destruct b; cbn [tend dend].
    + exact (cgsem_sgen_pair_one _ _ _ _ _ _ _ _ _ _ Dc HU K Ha1p).
    + exact (cgsem_sgen_pair_refl _ _ _ _ _ _ _ _ _ _ Dc HU K d0 Ha1p
        (E_or_l _ _ _ (CartesianInterval_Conj.Entailment.E_refl _ _))).
  - intros b Delta tau rho delta Hg; rewrite ty_dsubst1_shift, tm_dsubst1_pair, tm_dsubst1_scontr_second,
      tm_dsubst1_scontr_line, tm_dsubst1_sgen_first.
    pose proof (ggsdata_inst _ _ _ _ _ _ _ _ _ _ D _ _ _ _ Hg) as Ds.
    pose proof (genv_wf_ty _ _ _ _ _ _ (proj1 Hg) _ HS) as HSi; rewrite ty_inst_singleton in HSi.
    rewrite tm_inst_sgen_pair, ty_inst_singleton; destruct b; cbn [tend dend dsubst tm_dsubst tm_subst].
    + exact (sgen_pair_end1 _ _ _ _ _ _ _ Ds HSi).
    + rewrite tm_dsubst_trefl, tm_subst_trefl; exact (sgen_pair_end0 _ _ _ _ _ _ _ Ds HSi).
  - exact (ggsem_ty_of _ _ _ _ _ _ (gsem_ty_dshift _ _ _ HS IS)).
  - change (ty_dshift S1) with (ty_dsubst dshift S1); rewrite ty_dsubst_singleton, tm_dsubst1_scontr_line.
    exact (ggsem_sgen_pair _ _ _ _ _ _ _ _ _ _ D1 HU K1 HS1 (dvar 0)).
Qed.

End Path.
