(** The fundamental lemma of the computability predicates for open
    terms of C1b: a type or term judged under cofibrations has a
    computable image under every instance of dimensions that satisfies
    them followed by every computable substitution of terms.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), as C1b's
    closed Fundamental.v does, extended to terms with variables by the
    paper's quantification over substitutions [Δ ⊩ σ : Γ] (OpenSubst.v).
    Departure: Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) quantifies
    over pairs of substitutions forced equal, [I ⊩ σ = τ : Γ], and
    relates the two images; the lemma here is unary, at one computable
    substitution. Each rule is answered by the lemma for it: [if] by
    OpenIf.v, the abstraction and application of paths by rule Pa-C and
    its case of elements (§3, pp. 6 and 8),
    [com] by OpenKan.v. As in the closed lemma, judgmental equalities
    enter only through the closure of the predicates under them.

    System: CartesianPaths. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics Decision.
From Loquat.CartesianPaths Require Export OpenIf OpenKan.
Import ListNotations.

(** * Going under a binder of a dimension *)

(** An instance of a judgment's binder of a dimension, after an
    instance [ρ] and a computable substitution [τ], is an instance
    and a computable substitution of the judgment under the binder. *)
Lemma binder_inst phi Gamma rho tau Delta rho' r :
  Instances.sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  Instances.sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
  osub (fun n => tm_dsubst rho' (tau n))
    (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta).
Proof.
  intros Hs Hos; split; [now apply Instances.sat_shift, Instances.sat_comp |].
  rewrite dctx_dscons_dshift, <- dctx_comp; now apply osub_dsubst.
Qed.

Lemma ty_binder_inst r rho' tau rho A :
  ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
  = ty_subst (fun n => tm_dsubst rho' (tau n))
      (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A).
Proof.
  rewrite ty_dsubst_subst, ty_dsubst_dup_dscons; apply ty_subst_ext; intros n.
  apply tm_dsubst_dscons_dshift.
Qed.

Lemma tm_binder_inst r rho' tau rho t :
  tm_dsubst (dscons r rho') (tm_subst (dlift tau) (tm_dsubst (dup rho) t))
  = tm_subst (fun n => tm_dsubst rho' (tau n))
      (tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t).
Proof.
  rewrite tm_dsubst_subst, tm_dsubst_dup_dscons; apply tm_subst_ext; intros n.
  apply tm_dsubst_dscons_dshift.
Qed.

(** The image under a substitution of terms, after a substitution [σ] of
    dimensions, of a type under a path's binder, read at [r]. *)
Lemma ty_line_inst sigma r tau delta A :
  ty_dsubst1 r (ty_dsubst (dup sigma) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))
  = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst (dscons r (dcomp sigma delta)) A).
Proof. now rewrite ty_dsubst1_dup, ty_binder_inst. Qed.

(** * The premises of [com] at an instance and a substitution *)

Lemma kan_ok_inst_ctx phi Gamma A r r' a t b rho :
  kan_ok phi Gamma A r r' a t b -> Instances.sat rho phi ->
  kan_ok [] (dctx rho Gamma) (ty_dsubst (dup rho) A) (dsubst rho r) (dsubst rho r')
    (csubst rho a) (tm_dsubst (dup rho) t) (tm_dsubst rho b).
Proof.
  intros HK Hs; destruct (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as (HA & Ht & Hb & Htb).
  pose proof (sat_le _ _ Hs) as Hle.
  split; [| split; [| split]].
  - exact (proj1 (proj2 judg_cof_le) _ _ _ HA _ (cof_le_shift _ _ Hle)).
  - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht _
      (cof_le_cons _ _ _ (cof_le_shift _ _ Hle))).
  - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hb _ Hle).
  - exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Htb _ (cof_le_cons _ _ _ Hle)).
Qed.

Lemma kan_ok_subst Gamma Delta tau A r r' a t b :
  kan_ok [] Gamma A r r' a t b -> subst_ok [] tau Gamma Delta -> wf_ctx [] Delta ->
  kan_ok [] Delta (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t)
    (tm_subst tau b).
Proof.
  intros (HA & Ht & Hb & Htb) Hsub HD.
  pose proof (subst_ok_dshift _ _ _ _ Hsub) as Hsub'.
  pose proof (wf_ctx_dshift _ _ HD) as HD'.
  split; [| split; [| split]].
  - exact (proj1 (proj2 judg_subst) _ _ _ HA _ _ Hsub' HD').
  - exact (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Ht _ _ (subst_ok_cof _ _ _ _ _ Hsub')
             (wf_ctx_cof_weaken _ _ _ HD')).
  - rewrite <- ty_subst_dsubst1; exact (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Hb _ _ Hsub HD).
  - rewrite <- ty_subst_dsubst1, <- tm_subst_dsubst1.
    exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ Htb _ _
             (subst_ok_cof _ _ _ _ _ Hsub) (wf_ctx_cof_weaken _ _ _ HD)).
Qed.

(** * The fundamental lemma *)

Theorem fundamental_open :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall rho tau Delta,
     Instances.sat rho phi -> osub tau (dctx rho Gamma) Delta ->
     ocompty Delta (ty_subst tau (ty_dsubst rho A))) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall rho tau Delta,
     Instances.sat rho phi -> osub tau (dctx rho Gamma) Delta ->
     ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t))) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *)
    intros phi Gamma _ _ rho tau Delta Hs Hos; exact (proj1 Hos).
  - (* W_path *)
    intros phi Gamma A a0 a1 HA IHA Ha0 IHa0 Ha1 IHa1 rho tau Delta Hs Hos.
    pose proof (wf_ty_os phi Gamma rho tau Delta Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ (W_path _ _ _ _ _ HA Ha0 Ha1)) as Hw.
    pose proof (IHa0 rho tau Delta Hs Hos) as H0; pose proof (IHa1 rho tau Delta Hs Hos) as H1.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H0, H1.
    cbn [ty_dsubst ty_subst] in Hw |- *; rewrite ocompty_path;
      repeat split; [exact Hw | | exact H0 | exact H1].
    intros rho' r; rewrite ty_binder_inst.
    destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
    exact (IHA _ _ _ Hs' Hos').
  - (* T_var *)
    intros phi Gamma n A _ _ Hn rho tau Delta Hs Hos; cbn [tm_subst tm_dsubst].
    exact (proj2 Hos n _ (in_ctx_dsubst _ _ _ _ Hn)).
  - (* T_true *)
    intros phi Gamma _ _ rho tau Delta Hs Hos; cbn.
    split; [apply T_true, Hos |]; intros delta; exists ttrue; split; [constructor |].
    apply E_refl, T_true, wf_ctx_dsubst, Hos.
  - (* T_false *)
    intros phi Gamma _ _ rho tau Delta Hs Hos; cbn.
    split; [apply T_false, Hos |]; intros delta; exists tfalse; split; [constructor |].
    apply E_refl, T_false, wf_ctx_dsubst, Hos.
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC IHC Hu IHu Hv1 IHv1 Hv2 IHv2 rho tau Delta Hs Hos.
    assert (Hup : osub (up tau) (dctx rho (TBool :: Gamma)) (TBool :: Delta))
      by (apply osub_up, Hos).
    pose proof (IHu rho tau Delta Hs Hos) as Hu'; cbn [ty_dsubst ty_subst] in Hu'.
    pose proof (IHv1 rho tau Delta Hs Hos) as H1; pose proof (IHv2 rho tau Delta Hs Hos) as H2.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in H1, H2; cbn [tm_dsubst tm_subst] in H1, H2.
    cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_subst1, ty_subst_subst1.
    apply ocomp_if; [exact (proj1 Hos) | exact (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hup) (proj1 Hup) _ HC) | | |
      exact Hu' | exact H1 | exact H2].
    + (* The motive at each stage, with its variable reflected. *)
      intros delta.
      assert (Hd : osub (up (fun n => tm_dsubst delta (tau n)))
                     (dctx (fun m => dsubst delta (rho m)) (TBool :: Gamma))
                     (TBool :: dctx delta Delta)).
      { rewrite <- dctx_comp; apply (osub_up _ (dctx delta (dctx rho Gamma))), osub_dsubst, Hos. }
      pose proof (IHC _ _ _ (Instances.sat_comp _ _ _ Hs) Hd) as H.
      rewrite ty_dsubst_subst, ty_dsubst_comp; erewrite ty_subst_ext; [exact H |].
      intros [|n]; cbn; [reflexivity | apply tm_dsubst_ren].
    + (* The result type, the motive at the scrutinee. *)
      pose proof (IHC rho _ _ Hs (osub_scons _ _ _ _ Hos Hu')) as H.
      unfold ty_subst1; rewrite ty_subst_comp; erewrite ty_subst_ext; [exact H |].
      intros [|n]; cbn; [reflexivity |].
      rewrite tm_subst_ren; apply tm_subst_id.
  - (* T_plam *)
    intros phi Gamma A t a0 a1 Ht IHt H0 _ H1 _ rho tau Delta Hs Hos.
    pose proof (has_ty_os phi Gamma rho tau Delta Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ (T_plam _ _ _ _ _ _ Ht H0 H1)) as Hp.
    cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hp |- *.
    rewrite ocomp_path; split; [exact Hp |]; intros rho' r.
    destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
    pose proof (IHt _ _ _ Hs' Hos') as Hb.
    rewrite <- ty_binder_inst, <- tm_binder_inst in Hb.
    pose proof (has_ty_dsubst rho' _ _ _ Hp) as Hp'; cbn [ty_dsubst tm_dsubst] in Hp'.
    pose proof (E_path_beta _ _ _ _ _ _ r Hp') as Hbeta.
    rewrite ty_dsubst1_dup, tm_dsubst1_dup in Hbeta.
    apply ocomp_tm_eq with
      (tm_dsubst (dscons r rho') (tm_subst (dlift tau) (tm_dsubst (dup rho) t)));
      [exact Hb | apply E_sym, Hbeta |].
    cbn [tm_dsubst]; rewrite <- ty_dsubst1_dup; eapply T_papp; exact Hp'.
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ IHt rho tau Delta Hs Hos.
    pose proof (IHt rho tau Delta Hs Hos) as H; cbn [ty_dsubst ty_subst] in H.
    rewrite ocomp_path in H; destruct H as [_ H]; specialize (H dvar (dsubst rho r)).
    rewrite dctx_id, tm_dsubst_id in H.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1; exact H.
  - (* T_com *)
    intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _ rho tau Delta Hs Hos.
    pose proof (kan_ok_subst _ _ _ _ _ _ _ _ _
      (kan_ok_inst_ctx phi Gamma A r r' a t b rho (conj HA (conj Ht (conj Hb Htb))) Hs)
      (osub_ok _ _ _ Hos) (proj1 Hos)) as HK.
    pose proof (osub_dlift _ _ _ Hos) as Hos'; rewrite dshift_ctx_dsubst in Hos'.
    cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
    apply ocomp_com; [exact (proj1 Hos) | exact HK | | | ].
    + exact (IHA _ _ _ (Instances.sat_up _ _ Hs) Hos').
    + intros theta Hth.
      rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
      apply IHt.
      * apply Instances.sat_cons;
          [exact (Instances.sat_comp _ _ _ (Instances.sat_up _ _ Hs)) |].
        rewrite <- csubst_comp, csubst_up_shift; exact Hth.
      * rewrite <- dctx_comp; exact (osub_dsubst theta _ _ _ Hos').
    + pose proof (IHb rho tau Delta Hs Hos) as H.
      rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H; exact H.
  - (* T_abort *)
    intros phi Gamma A Hbot _ _ rho tau Delta Hs Hos; exfalso.
    exact (Semantics.consistent (Instances.sat_entails _ _ _ Hs Hbot)).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA _ Ht IHt Hu IHu Htu _ rho tau Delta Hs Hos.
    pose proof (has_ty_os phi Gamma rho tau Delta Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _
                  (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu)) as Hsp.
    cbn [tm_dsubst tm_subst] in *.
    destruct (Decision.entails_nil_or _ _ (Instances.sat_entails _ _ _ Hs Hab)) as [Ha | Hb].
    + apply ocomp_tm_eq with (tm_subst tau (tm_dsubst rho t));
        [apply IHt; [now apply Instances.sat_cons | exact Hos] | | exact Hsp].
      apply E_sym, E_split_l; [exact Hsp | exact Ha].
    + apply ocomp_tm_eq with (tm_subst tau (tm_dsubst rho u));
        [apply IHu; [now apply Instances.sat_cons | exact Hos] | | exact Hsp].
      apply E_sym, E_split_r; [exact Hsp | exact Hb].
  - (* T_conv *)
    intros phi Gamma t A B Ht IHt HAB _ rho tau Delta Hs Hos.
    exact (ocomp_conv _ _ _ _ (IHt rho tau Delta Hs Hos) (ty_eq_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ HAB)).
Qed.
