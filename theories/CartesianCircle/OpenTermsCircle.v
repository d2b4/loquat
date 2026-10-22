(** The clauses of C3's fundamental lemma of open terms for the rules
    of the circle: its formation, [base], [loop] and the eliminator
    [ind], whose computability at every instance and computable
    substitution follows from that of its premises by OpenS1ind.v.

    Source: Written here, following C2's OpenTerms.v (CartesianGlue),
    whose clause for [if] the clause for [ind] follows, and Sterling
    and Angiuli, Normalization for Cubical Type Theory, LICS 2021,
    arXiv 2101.11479v2, Fig. 2 (p. 4), for the rules, and Fig. 10
    (p. 21), for the computability of [base] and [loop].

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenTermsGlue, CartesianCircle.OpenS1ind,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenTermsGlue OpenS1ind.
Import ListNotations.

Lemma ocompty_s1_wf Gamma : wf_ctx [] Gamma -> ocompty Gamma TS1.
Proof. intros H; apply ocompty_s1; split; [exact H | split; [now apply W_s1 | exact I]]. Qed.

(** * Formation and introduction *)

Lemma ofund_ty_s1 phi Gamma : ofund_ty phi Gamma TS1.
Proof. intros rho tau Delta _ Hos; exact (ocompty_s1_wf _ (proj1 Hos)). Qed.

Lemma ofund_tm_base phi Gamma : ofund_tm phi Gamma tbase TS1.
Proof.
  intros rho tau Delta _ Hos; cbn.
  split; [exact (ocompty_s1_wf _ (proj1 Hos)) | exact (ocomp_base_at _ (proj1 Hos))].
Qed.

Lemma ofund_tm_loop phi Gamma r : ofund_tm phi Gamma (tloop r) TS1.
Proof.
  intros rho tau Delta _ Hos; cbn.
  split; [exact (ocompty_s1_wf _ (proj1 Hos)) | exact (ocomp_loop_at _ _ (proj1 Hos))].
Qed.

(** * The eliminator *)

Lemma ofund_tm_s1ind phi Gamma C b l x :
  wf_ty phi (TS1 :: Gamma) C -> ofund_ty phi (TS1 :: Gamma) C ->
  ofund_tm phi Gamma b (ty_subst1 tbase C) ->
  ofund_tm (cshift_ctx phi) (dshift_ctx Gamma) l
    (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  ofund_tm phi Gamma x TS1 ->
  ofund_tm phi Gamma (s1ind C b l x) (ty_subst1 x C).
Proof.
  intros HC IHC IHb IHl H0 H1 IHx rho tau Delta Hs Hos.
  pose proof (proj2 (IHx rho tau Delta Hs Hos)) as Hx; cbn [ty_dsubst ty_subst] in Hx.
  assert (Hup : osub (up tau) (dctx rho (TS1 :: Gamma)) (TS1 :: Delta))
    by (apply (osub_up _ _ _ TS1 Hos), ocompty_s1_wf, Hos).
  cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_subst1, ty_subst_subst1.
  assert (Hok : s1ind_ok Delta (ty_subst (up tau) (ty_dsubst rho C))
                  (tm_subst tau (tm_dsubst rho b))
                  (tm_subst (dlift tau) (tm_dsubst (dup rho) l))).
  { split; [exact (proj1 Hos) |].
    split; [exact (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hup) (proj1 Hup) _ HC) |].
    split; [| split; [| split; [| split; [| split]]]].
    - (* The motive at each stage, with its variable reflected. *)
      intros delta.
      assert (Hd : osub (up (fun n => tm_dsubst delta (tau n)))
                     (dctx (fun m => dsubst delta (rho m)) (TS1 :: Gamma))
                     (TS1 :: dctx delta Delta)).
      { rewrite <- dctx_comp; apply (osub_up _ (dctx delta (dctx rho Gamma)) _ TS1).
        - exact (osub_dsubst _ _ _ _ Hos).
        - apply ocompty_s1_wf, wf_ctx_dsubst, Hos. }
      pose proof (IHC _ _ _ (sat_comp _ _ _ Hs) Hd) as H.
      rewrite ty_dsubst_subst, ty_dsubst_comp; erewrite ty_subst_ext; [exact H |].
      intros [|n]; cbn; [reflexivity | apply tm_dsubst_ren].
    - (* The motive at each stage, at a computable point. *)
      intros delta y Hy.
      assert (Hd : osub (scons y (fun n => tm_dsubst delta (tau n)))
                     (dctx (fun m => dsubst delta (rho m)) (TS1 :: Gamma))
                     (dctx delta Delta)).
      { rewrite <- dctx_comp; apply (osub_scons _ (dctx delta (dctx rho Gamma)) _ TS1).
        - exact (osub_dsubst _ _ _ _ Hos).
        - exact Hy. }
      pose proof (IHC _ _ _ (sat_comp _ _ _ Hs) Hd) as H.
      rewrite ty_dsubst_subst, ty_dsubst_comp.
      erewrite ty_subst_ext; [rewrite ty_subst1_up; exact H |].
      intros [|n]; cbn; [reflexivity | apply tm_dsubst_ren].
    - pose proof (proj2 (IHb rho tau Delta Hs Hos)) as H.
      rewrite ty_dsubst_subst1, ty_subst_subst1 in H; exact H.
    - pose proof (osub_dlift _ _ _ Hos) as Hos'; rewrite dshift_ctx_dsubst in Hos'.
      pose proof (proj2 (IHl _ _ _ (sat_up _ _ Hs) Hos')) as H.
      rewrite ty_dsubst_subst1, ty_subst_subst1, ty_dsubst_up_shift, ty_subst_up_dlift,
        ty_subst_dshift in H.
      exact H.
    - pose proof (tm_eq_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ _ H0) as E.
      rewrite tm_dsubst_dsubst1, tm_subst_dsubst1, ty_dsubst_subst1, ty_subst_subst1 in E.
      exact E.
    - pose proof (tm_eq_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ _ H1) as E.
      rewrite tm_dsubst_dsubst1, tm_subst_dsubst1, ty_dsubst_subst1, ty_subst_subst1 in E.
      exact E. }
  split; [exact (s1ind_motive _ _ _ _ _ Hok Hx) | exact (ocomp_s1ind _ _ _ _ _ Hok Hx)].
Qed.

(** * Examples *)

(** [loop] at a variable is computable under no hypotheses. *)
Example ofund_tm_loop_var : ofund_tm [] [] (tloop (dvar 0)) TS1.
Proof. apply ofund_tm_loop. Qed.
