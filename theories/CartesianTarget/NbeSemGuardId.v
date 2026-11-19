(** Identity types in the guarded judgments of C5's completeness model
    (NbeSemGuard.v): guarded substitutions under a renaming at a later
    stage, the formation of identity types, and identity pairs, whose
    path is constant at the type's start where the pair's cofibration
    holds. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemForm.v ([csem_kripke])
    and NbeSemId.v, restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeCofSumId NbeKanIdLaws NbePerLeft NbeSemS1indNe NbeKanIdPair
  NbeKanSumInj NbeIdGlue NbeLineStage SubstLaws NbeSemPathLam NbeSemId NbeKanPiLaws NbeKanLine.
From Loquat.CartesianTarget Require Export NbeSemGuardEquiv.
Import ListNotations.

(** * Later stages under a renaming *)

Lemma cguard_kripke phi Gamma P a k delta tau rho xi sigma : csem_ctx phi (P :: Gamma) ->
  csat delta phi -> cereg rho -> cguard Gamma P a k delta tau rho ->
  cguard Gamma P a k (dcomp sigma delta) tau (cenv_ren xi (cenv_shift sigma rho)).
Proof.
  intros HG Hs G K s Ha.
  assert (Q : seq (dcomp (dcomp s sigma) delta) (dcomp s (dcomp sigma delta))) by apply dcomp_assoc.
  assert (Q1 : seq (dcomp dvar (dcomp (dcomp s sigma) delta)) (dcomp s (dcomp sigma delta)))
    by (intros n; rewrite (dcomp_id_l _ n); apply Q).
  pose proof (K _ (csat_seq _ _ _ (seq_sym _ _ Q) Ha)) as H.
  assert (G1 : cereg (cenv_shift (dcomp s sigma) rho)) by (apply cereg_shift, G).
  assert (HC : csctx (P :: Gamma) (dcomp dvar (dcomp (dcomp s sigma) delta)))
    by (apply (csem_ctx_csctx phi); [exact HG | apply csat_comp, csat_comp, Hs]).
  pose proof (csub_per_kripke _ _ _ _ _ _ xi dvar G1 G1 HC H) as H1.
  assert (G2 : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp s sigma) rho))))
    by (apply cereg_ren, cereg_shift, G1).
  assert (G3 : cereg (cenv_shift s (cenv_ren xi (cenv_shift sigma rho))))
    by (apply cereg_shift, cereg_ren, cereg_shift, G).
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ G2 G3 G2 G3 (ceenv_kripke_shift _ _ _ _ G)
    (ceenv_kripke_shift _ _ _ _ G) Q1 H1).
Qed.

Lemma cgsub_kripke phi Gamma P a k delta tau rho tau' rho' xi sigma : csem_ctx phi (P :: Gamma) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P a k delta tau rho tau' rho' ->
  csat (dcomp sigma delta) phi /\
  cereg (cenv_ren xi (cenv_shift sigma rho)) /\ cereg (cenv_ren xi (cenv_shift sigma rho')) /\
  cgsub Gamma P a k (dcomp sigma delta) tau (cenv_ren xi (cenv_shift sigma rho))
    tau' (cenv_ren xi (cenv_shift sigma rho')).
Proof.
  intros HG Hs G G' (E & K & K').
  destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
  split; [exact Hs1 | split; [exact G1 | split; [exact G1' |]]].
  split; [exact E1 | split; apply (cguard_kripke phi); assumption].
Qed.

(** * Formation *)

Theorem cgsem_ty_id phi Gamma P a k A A' a0 a0' a1 a1' :
  cgsem_ty_eq phi Gamma P a k A A' -> cgsem_tm_eq phi Gamma P a k a0 a0' A ->
  cgsem_tm_eq phi Gamma P a k a1 a1' A ->
  cgsem_ty_eq phi Gamma P a k (TId A a0 a1) (TId A' a0' a1').
Proof.
  intros (HG & l & HA) Ha0 Ha1; split; [exact HG |]; exists l.
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  assert (DA : forall xi sigma, teq l (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
      (ty_subst tau' A') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)
      (cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))).
  { intros xi sigma; destruct (cgsub_kripke _ _ _ _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
    exact (cteq_cper _ _ _ _ _ _ _ G1 G1' (HA _ _ _ _ _ Hs' G1 G1' E1)). }
  assert (DP : forall xi sigma,
      teq l (TPath (ty_dshift (ty_subst tau A)) (tm_subst tau a0) (tm_subst tau a1))
        (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
        (TPath (ty_dshift (ty_subst tau' A')) (tm_subst tau' a0') (tm_subst tau' a1'))
        (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)
        (cper (TPath (ty_dshift (ty_subst tau A)) (tm_subst tau a0) (tm_subst tau a1))
           (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))).
  { intros xi sigma; destruct (cgsub_kripke _ _ _ _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
    apply (cteq_cper _ _ _ _ _ _ _ G1 G1').
    set (X := cenv_ren xi (cenv_shift sigma rho)) in *; set (X' := cenv_ren xi (cenv_shift sigma rho')) in *;
      set (D := dcomp sigma delta) in *.
    eexists; eapply teq_path with
      (RA := fun s r => cper (ty_dshift (ty_subst tau A)) (cenv_shift s X) (dscons r (dcomp s D)))
      (RA0 := cper (ty_dshift (ty_subst tau A)) X (dscons d0 D))
      (RA1 := cper (ty_dshift (ty_subst tau A)) X (dscons d1 D)).
    - intros s r.
      pose proof (cereg_shift s _ G1) as G2; pose proof (cereg_shift s _ G1') as G2'.
      apply (cteq_cper _ _ _ _ _ _ _ G2 G2'), (cteq_dshift _ _ _ _ _ _ _ G2 G2').
      apply HA; [apply csat_comp, Hs1 | exact G2 | exact G2'
                | exact (cgsub_shift _ _ _ _ _ _ _ _ _ _ s HG Hs1 G1 G1' E1)].
    - apply (cteq_cper _ _ _ _ _ _ _ G1 G1'), (cteq_dshift _ _ _ _ _ _ _ G1 G1'), HA; assumption.
    - apply (cteq_cper _ _ _ _ _ _ _ G1 G1'), (cteq_dshift _ _ _ _ _ _ _ G1 G1'), HA; assumption.
    - apply (cper_dshift _ _ _ _ _ _ G1); exact (proj2 Ha0 _ _ _ _ _ Hs1 G1 G1' E1).
    - apply (cper_dshift _ _ _ _ _ _ G1); exact (proj2 Ha1 _ _ _ _ _ Hs1 G1 G1' E1).
    - apply releq_refl. }
  eexists; eapply teq_id with
    (RA := fun xi sigma => cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    (RP := fun xi sigma => cper (TPath (ty_dshift (ty_subst tau A)) (tm_subst tau a0) (tm_subst tau a1))
             (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)).
  - exact DA.
  - exact DP.
  - apply releq_refl.
  - intros xi sigma; destruct (cgsub_kripke _ _ _ _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
    exact (proj2 Ha0 _ _ _ _ _ Hs1 G1 G1' E1).
  - intros xi sigma; destruct (cgsub_kripke _ _ _ _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
    exact (proj2 Ha1 _ _ _ _ _ Hs1 G1 G1' E1).
  - intros xi sigma e' He; exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
      (cereg_ren _ _ (cereg_shift _ _ G')) He (DA xi sigma)).
Qed.

(** * Pairs *)

Theorem cgsem_idpair phi Gamma P c k A a0 a1 a a' p p' :
  cgsem_ty_eq phi Gamma P c k (TId A a0 a1) (TId A a0 a1) -> cof_eq phi a a' ->
  cgsem_tm_eq phi Gamma P c k p p' (TPath (ty_dshift A) a0 a1) ->
  cgsem_tm_eq (a :: phi) Gamma P c k p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
  cgsem_tm_eq phi Gamma P c k (idpair a p) (idpair a' p') (TId A a0 a1).
Proof.
  intros HI (Ea & Ea') Hp Hc; pose proof (proj1 HI) as HG.
  split; [exact HI |]; intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  pose proof (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ HG Hs G G' E) as El.
  destruct (proj2 HI) as (l & H); pose proof (H _ _ _ _ _ Hs G G El) as CI; cbn [ty_subst] in CI.
  destruct CI as (R & D).
  destruct (teq_id_inv _ _ _ _ _ _ _ _ _ _ _ _ _ D) as (RA & RP & DA & DP & _ & H0 & _).
  set (At := ty_subst tau A) in *; set (pt := tm_subst tau p) in *; set (L := ceval (idpair a pt) rho delta).
  set (L' := ceval (idpair a' (tm_subst tau' p')) rho' delta).
  set (Yt := TPath (ty_dshift At) (tm_subst tau a0) (tm_subst tau a1)).
  pose proof (proj2 Hp _ _ _ _ _ Hs G G' E) as P0; cbn [ty_subst] in P0; rewrite ty_subst_dshift in P0.
  fold At pt Yt in P0.
  assert (KP : forall d, creg d -> cper Yt rho delta (cidpath d) (ceval pt rho delta) -> forall xi sigma,
             cper Yt (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
               (cidpath (cren xi (comp_shift sigma d))) (ceval pt (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))).
  { intros d Rd Bd xi sigma.
    assert (GE : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
    pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G GE (ex_intro _ _ (DP xi sigma)) Bd) as PK.
    exact (cper_ext _ _ _ _ _ _ _ GE (comp_eq_sym _ _ (cidpath_ren xi (comp_shift sigma d)))
      (comp_eq_eval_kripke _ _ _ _ _ G)
      (creg_idpath _ (creg_ren _ _ (creg_shift _ _ Rd))) (creg_eval _ _ _ GE) PK). }
  assert (BL : cper Yt rho delta (cidpath L) (ceval pt rho delta)).
  { apply (cper_l_ccof _ _ _ (ceval pt rho delta)); [exact G | apply creg_idpath, creg_eval, G
      | apply ccof_sym, ccof_eval_idpath, G |].
    exact (cper_trans _ _ _ _ _ _ G P0 (cper_sym _ _ _ _ _ G P0)). }
  assert (BL' : cper Yt rho delta (cidpath L') (ceval pt rho delta)).
  { apply (cper_l_ccof _ _ _ (ceval (tm_subst tau' p') rho' delta)); [exact G | apply creg_idpath, creg_eval, G'
      | apply ccof_sym, ccof_eval_idpath, G' |].
    exact (cper_sym _ _ _ _ _ G P0). }
  pose proof (KP L (creg_eval _ _ _ G) BL) as KL; pose proof (KP L' (creg_eval _ _ _ G') BL') as KL'.
  apply (cper_id_intro l At (tm_subst tau a0) (tm_subst tau a1) rho delta L L' G (ex_intro _ _ D)
           (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  - intros xi sigma.
    assert (GE : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
    split; [apply cstab_ren, idpair_cstab, G |]; split; [apply cstab_ren, idpair_cstab, G' |].
    left; exists (csubst (dcomp (dcomp dvar sigma) delta) a), (csubst (dcomp (dcomp dvar sigma) delta) a').
    split; [apply cidp_ren, idpair_cidp |]; split; [apply cidp_ren, idpair_cidp |].
    split; [| exact (cper_trans _ _ _ _ _ _ GE (KL xi sigma) (cper_sym _ _ _ _ _ GE (KL' xi sigma)))].
    intros x; rewrite !idpair_sat_iff.
    pose proof (csat_comp _ (dcomp x sigma) _ Hs) as Hx.
    split; intros Hx1; [exact (csat_entails _ _ _ (csat_cons _ _ _ Hx Hx1) Ea)
                       | exact (csat_entails _ _ _ (csat_cons _ _ _ Hx Hx1) Ea')].
  - intros d xi sigma cf Hd X s r0 Hs0.
    set (S0 := dcomp s sigma) in *.
    destruct (cgsub_kripke _ _ _ _ _ _ _ _ _ _ xi S0 HG Hs G G' E) as (Hs2 & G2 & G2' & E2).
    assert (Ha : Semantics.sat (dcomp S0 delta) a).
    { destruct Hd as [-> | ->].
      - rewrite (idpair_cf _ _ _ _ _ _ G X), idpair_sat_iff in Hs0; exact Hs0.
      - rewrite (idpair_cf _ _ _ _ _ _ G' X), idpair_sat_iff in Hs0.
        exact (csat_entails _ _ _ (csat_cons _ _ _ Hs2 Hs0) Ea'). }
    assert (Kd : cper Yt (cenv_ren xi (cenv_shift S0 rho)) (dcomp S0 delta)
                   (cidpath (cren xi (comp_shift S0 d))) (ceval pt (cenv_ren xi (cenv_shift S0 rho)) (dcomp S0 delta)))
      by (destruct Hd as [-> | ->]; [apply KL | apply KL']).
    pose proof (proj2 Hc _ _ _ _ _ (csat_cons _ _ _ Hs2 Ha) G2 G2
                  (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ HG Hs2 G2 G2' E2)) as Hq.
    cbn [ty_subst tm_subst] in Hq; rewrite ty_subst_dshift, tm_subst_dshift in Hq; fold At pt Yt in Hq.
    pose proof (cper_path_at _ _ _ _ _ _ _ r0 G2 (cper_trans _ _ _ _ _ _ G2 Kd Hq)) as Q.
    apply (proj1 (cper_dshift _ _ _ r0 _ _ G2)) in Q.
    apply (cper_r_ccof _ _ _ _ _ (ceval (tm_dshift (tm_subst tau a0)) (cenv_ren xi (cenv_shift S0 rho)) (dscons r0 (dcomp S0 delta)))) in Q;
      [| exact G2 | apply creg_eval, G2 | apply ccof_papp_plam, G2].
    refine (cper_dshift_end _ _ _ _ _ _ G2 _ Q).
    exact (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G2 G2 (DA xi S0)) (H0 xi S0)).
  - intros d xi sigma tau0 m A2 a02 a12 rho2 delta2 e Hd He; exfalso.
    destruct Hd as [-> | ->].
    + exact (cidp_cneut _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G))) _ e (idpair_cidp _ _ _ _ _)
        (NbeReflectSum.cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G) He)).
    + exact (cidp_cneut _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G'))) _ e (idpair_cidp _ _ _ _ _)
        (NbeReflectSum.cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G') He)).
Qed.

(** * Examples *)

(** The pair of [⊤] and a path variable of [bool] from [true] to
    itself, guarded by [⊤] to the constant path, is an element of the
    identity type: over every related substitution it would not be. *)
Example cgsem_idpair_var :
  cgsem_tm_eq [] [] (TPath TBool ttrue ttrue) ctop (plam ttrue)
    (idpair ctop (var 0)) (idpair ctop (var 0)) (TId TBool ttrue ttrue).
Proof.
  assert (Hp : forall phi, csem_has_ty phi [] (plam ttrue) (TPath TBool ttrue ttrue))
    by (intros phi; apply csem_plam; apply csem_true; exact I).
  assert (HG : forall phi, csem_ctx phi [TPath TBool ttrue ttrue])
    by (intros phi; exact (csem_ctx_cons _ _ _ (csem_ctx_nil _) (proj1 (Hp phi)))).
  assert (Hv : csem_has_ty [] [TPath TBool ttrue ttrue] (var 0) (TPath TBool ttrue ttrue))
    by (apply csem_var; [apply HG | exact (in_here [] _)]).
  apply cgsem_idpair.
  - apply cgsem_ty_of, csem_wf_id; [apply csem_bool | apply csem_true | apply csem_true]; apply HG.
  - split; apply CartesianInterval_Conj.Entailment.E_hyp; left; reflexivity.
  - exact (cgsem_tm_of _ _ _ _ _ _ _ _ Hv).
  - exact (cgsem_head [] [] _ ctop _ (HG _) (proj1 (Hp _))).
Qed.
