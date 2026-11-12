(** The fundamental lemma of the computability predicates for open
    terms of C1c: a type or term judged under cofibrations has a
    computable image under every instance of dimensions that satisfies
    them followed by every computable substitution of terms, and so
    does the type of a term and of each variable of a context.

    Source: Written here, following C1b's OpenFundamental.v
    (CartesianPaths), and through it Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), whose
    [Γ ⊨ a : A] includes the computability of [A] (Remark 4.2 (5),
    p. 17), as the term clause here does. Departure: Theorem 4.3's
    [Γ ⊨ J] (Definition 4.1, p. 16) quantifies over pairs of
    substitutions forced equal, [I ⊩ σ = τ : Γ], and relates the two
    images; the lemma here is unary, at one computable substitution.
    Each rule is answered by the lemma for it: [if] by OpenIf.v, Π and Σ
    by their computability at every stage (rules Pi-C and Si-C and their
    cases of elements, §3, pp. 6–7) with the β-equations, paths by Case
    Pa-C (§3, p. 8), [com] by OpenKanPi.v, and conversion by
    OpenConversion.v and OpenTypeConv.v. Judgmental equalities enter
    only through the closure of the predicates under
    them.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics Decision.
From Loquat.CartesianPiSigma Require Export OpenIntro OpenIf OpenKanPi.
From Loquat.CartesianPiSigma Require Import Injectivity KanTyping.
Import ListNotations.

(** * The fundamental lemma *)

Theorem fundamental_open :
  (forall phi Gamma, wf_ctx phi Gamma -> forall rho tau Delta,
     Instances.sat rho phi -> osub tau (dctx rho Gamma) Delta ->
     forall n A, in_ctx Gamma n A -> ocompty Delta (ty_subst tau (ty_dsubst rho A))) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> ofund_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall rho tau Delta,
     Instances.sat rho phi -> osub tau (dctx rho Gamma) Delta ->
     ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
     ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t))) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  unfold ofund_ty; apply judg_mut; try (intros; exact I).
  - (* C_nil *)
    intros phi rho tau Delta _ _ n A Hn; inversion Hn.
  - (* C_cons *)
    intros phi Gamma A _ IHG _ IHA rho tau Delta Hs Hos n B Hn.
    cbn [map] in Hos; pose proof (osub_tail _ _ _ _ Hos) as Hos'.
    inversion Hn as [? ? | ? ? A' ? Hn']; subst; rewrite ty_dsubst_ren, ty_subst_ren.
    + exact (IHA _ _ _ Hs Hos').
    + exact (IHG _ _ _ Hs Hos' _ _ Hn').
  - (* W_bool *)
    intros phi Gamma _ _ rho tau Delta Hs Hos; cbn.
    exact (ocompty_bool_wf _ (proj1 Hos)).
  - (* W_pi *)
    intros phi Gamma A B HA IHA HB IHB rho tau Delta Hs Hos.
    pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ (W_pi _ _ _ _ HA HB))
      as Hw.
    cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_pi.
    split; [exact (proj1 Hos) | split; [exact Hw |]].
    exact (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos).
  - (* W_sigma *)
    intros phi Gamma A B HA IHA HB IHB rho tau Delta Hs Hos.
    pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ (W_sigma _ _ _ _ HA HB))
      as Hw.
    cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_sigma.
    split; [exact (proj1 Hos) | split; [exact Hw |]].
    exact (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos).
  - (* W_path *)
    intros phi Gamma A a0 a1 HA IHA Ha0 IHa0 Ha1 IHa1 rho tau Delta Hs Hos.
    pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _
                  (W_path _ _ _ _ _ HA Ha0 Ha1)) as Hw.
    pose proof (proj2 (IHa0 rho tau Delta Hs Hos)) as H0.
    pose proof (proj2 (IHa1 rho tau Delta Hs Hos)) as H1.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H0, H1.
    cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_path.
    split; [exact (proj1 Hos) | split; [exact Hw | split; [| split; [exact H0 | exact H1]]]].
    intros rho' r; rewrite ty_binder_inst.
    destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
    exact (IHA _ _ _ Hs' Hos').
  - (* T_var *)
    intros phi Gamma n A _ IHG Hn rho tau Delta Hs Hos; cbn [tm_subst tm_dsubst].
    split; [exact (IHG _ _ _ Hs Hos _ _ Hn) |].
    exact (proj2 Hos n _ (in_ctx_dsubst _ _ _ _ Hn)).
  - (* T_true *)
    intros phi Gamma _ _ rho tau Delta Hs Hos; cbn.
    split; [exact (ocompty_bool_wf _ (proj1 Hos)) |].
    split; [apply T_true, Hos |]; intros delta; exists ttrue; split; [constructor |].
    apply E_refl, T_true, wf_ctx_dsubst, Hos.
  - (* T_false *)
    intros phi Gamma _ _ rho tau Delta Hs Hos; cbn.
    split; [exact (ocompty_bool_wf _ (proj1 Hos)) |].
    split; [apply T_false, Hos |]; intros delta; exists tfalse; split; [constructor |].
    apply E_refl, T_false, wf_ctx_dsubst, Hos.
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC IHC Hu IHu Hv1 IHv1 Hv2 IHv2 rho tau Delta Hs Hos.
    assert (Hup : osub (up tau) (dctx rho (TBool :: Gamma)) (TBool :: Delta))
      by (apply (osub_up _ _ _ TBool Hos), ocompty_bool_wf, Hos).
    pose proof (proj2 (IHu rho tau Delta Hs Hos)) as Hu'; cbn [ty_dsubst ty_subst] in Hu'.
    pose proof (IHv1 rho tau Delta Hs Hos) as [HT1 H1].
    pose proof (IHv2 rho tau Delta Hs Hos) as [HT2 H2].
    rewrite ty_dsubst_subst1, ty_subst_subst1 in HT1, HT2, H1, H2;
      cbn [tm_dsubst tm_subst] in HT1, HT2, H1, H2.
    cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_subst1, ty_subst_subst1.
    assert (HCu : ocompty Delta (ty_subst1 (tm_subst tau (tm_dsubst rho u))
                                   (ty_subst (up tau) (ty_dsubst rho C)))).
    { rewrite ty_subst1_up; exact (IHC rho _ _ Hs (osub_scons _ _ _ TBool _ Hos Hu')). }
    split; [exact HCu |].
    apply ocomp_if; [exact (proj1 Hos) | exact (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hup) (proj1 Hup) _ HC) | |
      exact HCu | exact HT1 | exact HT2 | exact Hu' | exact H1 | exact H2].
    (* The motive at each stage, with its variable reflected. *)
    intros delta.
    assert (Hd : osub (up (fun n => tm_dsubst delta (tau n)))
                   (dctx (fun m => dsubst delta (rho m)) (TBool :: Gamma))
                   (TBool :: dctx delta Delta)).
    { rewrite <- dctx_comp; apply (osub_up _ (dctx delta (dctx rho Gamma)) _ TBool).
      - exact (osub_dsubst _ _ _ _ Hos).
      - apply ocompty_bool_wf, wf_ctx_dsubst, Hos. }
    pose proof (IHC _ _ _ (sat_comp _ _ _ Hs) Hd) as H.
    rewrite ty_dsubst_subst, ty_dsubst_comp; erewrite ty_subst_ext; [exact H |].
    intros [|n]; cbn; [reflexivity | apply tm_dsubst_ren].
  - (* T_lam *)
    intros phi Gamma A B t HA IHA Ht IHt rho tau Delta Hs Hos.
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
  - (* T_app *)
    intros phi Gamma A B t u _ IHt _ IHu rho tau Delta Hs Hos.
    destruct (IHt rho tau Delta Hs Hos) as [HT Ht']; destruct (IHu rho tau Delta Hs Hos) as [_ Hu'].
    cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
    rewrite ty_dsubst_subst1, ty_subst_subst1.
    apply ocompty_pi in HT as (_ & _ & Hf).
    destruct (ocompfam_here _ _ _ Hf (proj1 Hos)) as [_ Hf'].
    split; [exact (Hf' _ Hu') | exact (ocomp_app_here _ _ _ _ _ (proj1 Hos) Ht' Hu')].
  - (* T_pair *)
    intros phi Gamma A B u v HA IHA HB IHB Hu IHu Hv IHv rho tau Delta Hs Hos.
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
  - (* T_fst *)
    intros phi Gamma A B t _ IHt rho tau Delta Hs Hos.
    destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
    cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
    apply ocompty_sigma in HT as (_ & _ & Hf).
    split; [exact (proj1 (ocompfam_here _ _ _ Hf (proj1 Hos))) | exact (proj1 (ocomp_proj _ _ _ _ Ht'))].
  - (* T_snd *)
    intros phi Gamma A B t _ IHt rho tau Delta Hs Hos.
    destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
    cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
    rewrite ty_dsubst_subst1, ty_subst_subst1; cbn [tm_dsubst tm_subst].
    apply ocompty_sigma in HT as (_ & _ & Hf).
    destruct (ocomp_proj _ _ _ _ Ht') as [H1 H2].
    split; [exact (proj2 (ocompfam_here _ _ _ Hf (proj1 Hos)) _ H1) | exact H2].
  - (* T_plam *)
    intros phi Gamma A t a0 a1 Ht IHt H0 _ H1 _ rho tau Delta Hs Hos.
    pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _
                  (T_plam _ _ _ _ _ _ Ht H0 H1)) as Hp.
    cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hp |- *.
    apply (ocomp_plam _ _ _ _ _ (proj1 Hos) Hp); intros rho' r.
    destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
    destruct (IHt _ _ _ Hs' Hos') as [HT Hb].
    rewrite <- ty_binder_inst in HT, Hb; rewrite <- tm_binder_inst in Hb.
    split; [exact HT | exact Hb].
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ IHt rho tau Delta Hs Hos.
    destruct (IHt rho tau Delta Hs Hos) as [HT Ht']; cbn [ty_dsubst ty_subst] in HT, Ht'.
    apply ocompty_path in HT as (_ & _ & HL & _); rewrite ocomp_path in Ht'.
    destruct Ht' as [_ Ht']; specialize (Ht' dvar (dsubst rho r)); specialize (HL dvar (dsubst rho r)).
    rewrite dctx_id, tm_dsubst_id in Ht'; rewrite dctx_id in HL.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1; cbn [tm_dsubst tm_subst].
    split; [exact HL | exact Ht'].
  - (* T_com *)
    intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _ rho tau Delta Hs Hos.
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
    + intros theta Hth.
      rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
      apply IHt.
      * apply sat_cons; [exact (sat_comp _ _ _ (sat_up _ _ Hs)) |].
        rewrite <- csubst_comp, csubst_up_shift; exact Hth.
      * rewrite <- dctx_comp; exact (osub_dsubst theta _ _ _ Hos').
    + pose proof (proj2 (IHb rho tau Delta Hs Hos)) as H.
      rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H; exact H.
  - (* T_abort *)
    intros phi Gamma A Hbot _ _ rho tau Delta Hs Hos; exfalso.
    exact (Semantics.consistent (sat_entails _ _ _ Hs Hbot)).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA IHA Ht IHt Hu IHu Htu _ rho tau Delta Hs Hos.
    pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _
                  (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu)) as Hsp.
    pose proof (IHA rho tau Delta Hs Hos) as HT.
    split; [exact HT |].
    cbn [tm_dsubst tm_subst] in *.
    destruct (Decision.entails_nil_or _ _ (sat_entails _ _ _ Hs Hab)) as [Ha | Hb].
    + apply ocomp_tm_eq with (tm_subst tau (tm_dsubst rho t));
        [exact HT | apply IHt; [now apply sat_cons | exact Hos] | | exact Hsp].
      apply E_sym, E_split_l; [exact Hsp | exact Ha].
    + apply ocomp_tm_eq with (tm_subst tau (tm_dsubst rho u));
        [exact HT | apply IHu; [now apply sat_cons | exact Hos] | | exact Hsp].
      apply E_sym, E_split_r; [exact Hsp | exact Hb].
  - (* T_conv *)
    intros phi Gamma t A B _ IHt HAB _ rho tau Delta Hs Hos.
    pose proof (ty_eq_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ HAB) as HAB'.
    destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
    split; [exact (ocompty_conv _ _ _ HAB' HT) | exact (ocomp_conv _ _ _ _ (proj1 Hos) HAB' Ht')].
Qed.

(** * Examples *)

(** A closed boolean judged under no hypotheses is computable. *)
Example ocomp_closed_bool t : has_ty [] [] t TBool -> ocomp [] TBool t.
Proof.
  intros Ht.
  pose proof (proj2 (proj1 (proj2 (proj2 fundamental_open)) _ _ _ _ Ht dvar var []
                       (fun c Hc => match Hc with end) osub_nil)) as H.
  rewrite tm_dsubst_id, tm_subst_id in H; exact H.
Qed.
