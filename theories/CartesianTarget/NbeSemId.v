(** The semantic rules of C5's completeness model for identity types:
    formation and congruence ([W_id], [TE_id]), and their elements, the
    pairs [idpair a p] of a cofibration and a path that is constant at
    [a0] where the cofibration holds, with their congruence
    ([T_idpair], [E_idpair]; NbeSemJudg.v states the judgments). The
    relation at [TId A a0 a1] asks, at every renaming and stage, the
    relation of [A] and of the path type of the identity type
    ([teq_id]), the latter built here from [A]'s by [teq_path], at
    [A] weakened by a dimension. A pair's value reads a pair at every
    stage, whose cofibration is the pair's own at that stage and whose
    path is cofinal with the path's value; where the cofibration holds,
    the path is the constant path's, so at every dimension its end
    [a0]. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemPath.v for path types,
    NbeSemSum.v for sums and NbeKanIdPair.v, two compositions reading
    pairs related at an identity type. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanIdLaws NbePerLeft NbeSemS1indNe NbeKanIdPair
  NbeKanSumInj NbeIdGlue NbeLineStage NbeStageCases SubstLaws NbeSemPathLam.
From Loquat.CartesianTarget Require Export NbeSemForm.
Import ListNotations.

(** * Formation *)

(** Identity types whose underlying types are equal at a level, and
    whose ends are equal there, are equal at that level. *)
Lemma csem_ty_lvl_id phi Gamma A A' a0 a0' a1 a1' l : csem_ctx phi Gamma ->
  csem_ty_lvl phi Gamma l A A' -> csem_tm_eq phi Gamma a0 a0' A -> csem_tm_eq phi Gamma a1 a1' A ->
  csem_ty_lvl phi Gamma l (TId A a0 a1) (TId A' a0' a1').
Proof.
  intros HG HA Ha0 Ha1 delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  assert (DA : forall xi sigma, teq l (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
      (ty_subst tau' A') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)
      (cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))).
  { intros xi sigma; destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
    exact (cteq_cper _ _ _ _ _ _ _ G1 G1' (HA _ _ _ _ _ Hs' G1 G1' E1)). }
  assert (DP : forall xi sigma,
      teq l (TPath (ty_dshift (ty_subst tau A)) (tm_subst tau a0) (tm_subst tau a1))
        (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
        (TPath (ty_dshift (ty_subst tau' A')) (tm_subst tau' a0') (tm_subst tau' a1'))
        (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)
        (cper (TPath (ty_dshift (ty_subst tau A)) (tm_subst tau a0) (tm_subst tau a1))
           (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))).
  { intros xi sigma; destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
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
      apply HA; [apply csat_comp, Hs1 | exact G2 | exact G2' | exact (csem_shift _ _ _ _ _ _ _ s HG Hs1 G1 G1' E1)].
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
  - intros xi sigma; destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
    exact (proj2 Ha0 _ _ _ _ _ Hs1 G1 G1' E1).
  - intros xi sigma; destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
    exact (proj2 Ha1 _ _ _ _ _ Hs1 G1 G1' E1).
  - intros xi sigma e' He; exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
      (cereg_ren _ _ (cereg_shift _ _ G')) He (DA xi sigma)).
Qed.

Corollary csem_ty_id phi Gamma A A' a0 a0' a1 a1' :
  csem_ty_eq phi Gamma A A' -> csem_tm_eq phi Gamma a0 a0' A -> csem_tm_eq phi Gamma a1 a1' A ->
  csem_ty_eq phi Gamma (TId A a0 a1) (TId A' a0' a1').
Proof.
  intros (HG & l & HA) Ha0 Ha1; split; [exact HG |].
  exists l; exact (csem_ty_lvl_id _ _ _ _ _ _ _ _ _ HG HA Ha0 Ha1).
Qed.

Corollary csem_wf_id phi Gamma A a0 a1 :
  csem_wf_ty phi Gamma A -> csem_has_ty phi Gamma a0 A -> csem_has_ty phi Gamma a1 A ->
  csem_wf_ty phi Gamma (TId A a0 a1).
Proof. apply csem_ty_id. Qed.

(** * Pairs *)

(** A pair's path is cofinal with the path's value. *)
Lemma ccof_eval_idpath a p rho delta : cereg rho ->
  ccof (cidpath (ceval (idpair a p) rho delta)) (ceval p rho delta).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    exact (eval_le k (S k) p (cat rho (S k)) (cat rho (S k)) delta sigma (le_S _ _ (le_n _)) (env_le_refl _)).
  - exists (S m); intros sigma.
    exact (eval_le m m p (cat rho m) (cat rho (S m)) delta sigma (le_n _) (cat_le _ _ _ G (le_S _ _ (le_n _)))).
Qed.

(** A pair's value reads a pair at every stage, whose cofibration is
    the pair's at that stage. *)
Lemma idpair_cidp a p rho delta sigma :
  cidp (comp_shift sigma (ceval (idpair a p) rho delta)) (csubst (dcomp (dcomp dvar sigma) delta) a).
Proof. exists 1, (eval 0 p (cat rho 1) delta (dcomp dvar sigma)); reflexivity. Qed.

Lemma idpair_cf a p rho delta sigma cf : cereg rho ->
  cidp (comp_shift sigma (ceval (idpair a p) rho delta)) cf -> cf = csubst (dcomp (dcomp dvar sigma) delta) a.
Proof.
  intros G X; exact (cidp_unique _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G))) _ _ X (idpair_cidp _ _ _ _ _)).
Qed.

Lemma idpair_sat_iff a delta sigma s :
  Semantics.sat s (csubst (dcomp (dcomp dvar sigma) delta) a) <-> Semantics.sat (dcomp (dcomp s sigma) delta) a.
Proof.
  rewrite sat_csubst_dcomp; apply CartesianInterval_Conj.Semantics.sat_ext.
  apply (dcomp_seq _ _ _ _ (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_id_l sigma)) (seq_refl delta)).
Qed.

Lemma idpair_cstab a p rho delta sigma : cereg rho -> cstab (comp_shift sigma (ceval (idpair a p) rho delta)).
Proof.
  intros G s; split; [| split].
  - intros ([| m] & Hm); discriminate Hm.
  - intros ([| m] & Hm); discriminate Hm.
  - intros cf X; rewrite (idpair_cf _ _ _ _ _ _ G X).
    exists (csubst (dcomp (dcomp dvar (dcomp s sigma)) delta) a); split.
    + apply (cidp_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s sigma _ (creg_eval _ _ _ G)))), idpair_cidp.
    + intros x; rewrite idpair_sat_iff, Semantics.sat_csubst.
      change (fun n => dsubst x (s n)) with (dcomp x s); rewrite idpair_sat_iff.
      apply CartesianInterval_Conj.Semantics.sat_ext.
      apply (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_assoc_seq _ _ _ _ (seq_refl _))) (seq_refl delta)).
Qed.

(** A term weakened by a dimension, evaluated at a stage extended by a
    dimension, is the term: what is related to the one is related to
    the other. *)
Lemma cper_dshift_end A E D x u c : cereg E -> cper A E D (ceval u E D) (ceval u E D) ->
  cper A E D c (ceval (tm_dshift u) E (dscons x D)) -> cper A E D c (ceval u E D).
Proof.
  intros G R0 H; refine (cper_trans _ _ _ _ _ _ G H _).
  apply (cper_l_eq _ _ _ (comp_shift dvar (ceval (tm_dshift u) E (dscons x D))));
    [exact G | apply creg_eval, G | apply comp_eq_shift_dvar, creg_eval, G |].
  apply (cper_l_wung _ _ _ _ _ _ _ _ _ G G).
  apply (cper_l_eq _ _ _ (ceval u E D)); [exact G | apply creg_eval, cereg_shift, G | | exact R0].
  apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_dvar, G | apply seq_sym, dcomp_id_l].
Qed.

(** The rule: a pair is an element of the identity type, and pairs with
    interprovable cofibrations and equal paths are equal there. *)
Lemma csem_idpair phi Gamma A a0 a1 a a' p p' :
  csem_wf_ty phi Gamma (TId A a0 a1) -> cof_eq phi a a' ->
  csem_tm_eq phi Gamma p p' (TPath (ty_dshift A) a0 a1) ->
  csem_tm_eq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
  csem_tm_eq phi Gamma (idpair a p) (idpair a' p') (TId A a0 a1).
Proof.
  intros HI (Ea & Ea') Hp Hc; pose proof (proj1 HI) as HG.
  split; [exact HI |]; intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  pose proof (csem_ctx_csctx _ _ _ HG Hs) as HC.
  pose proof (csub_per_refl_l _ _ _ _ _ _ HC G G' E) as El.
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
    destruct (csem_kripke _ _ _ _ _ _ _ xi S0 HG Hs G G' E) as (Hs2 & G2 & G2' & E2).
    assert (Ha : Semantics.sat (dcomp S0 delta) a).
    { destruct Hd as [-> | ->].
      - rewrite (idpair_cf _ _ _ _ _ _ G X), idpair_sat_iff in Hs0; exact Hs0.
      - rewrite (idpair_cf _ _ _ _ _ _ G' X), idpair_sat_iff in Hs0.
        exact (csat_entails _ _ _ (csat_cons _ _ _ Hs2 Hs0) Ea'). }
    assert (Kd : cper Yt (cenv_ren xi (cenv_shift S0 rho)) (dcomp S0 delta)
                   (cidpath (cren xi (comp_shift S0 d))) (ceval pt (cenv_ren xi (cenv_shift S0 rho)) (dcomp S0 delta)))
      by (destruct Hd as [-> | ->]; [apply KL | apply KL']).
    pose proof (proj2 Hc _ _ _ _ _ (csat_cons _ _ _ Hs2 Ha) G2 G2
                  (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs2) G2 G2' E2)) as Hq.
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

(** At the empty context, [Id bool true true] is a type, and the pair
    of any cofibration with the constant path at [true] is an element
    of it. *)
Example csem_id_true : csem_wf_ty [] [] (TId TBool ttrue ttrue).
Proof. apply csem_wf_id; [apply csem_bool | apply csem_true | apply csem_true]; exact I. Qed.

Example csem_idpair_true a : csem_has_ty [] [] (idpair a (plam ttrue)) (TId TBool ttrue ttrue).
Proof.
  assert (Hp : forall phi, csem_has_ty phi [] (plam ttrue) (TPath TBool ttrue ttrue))
    by (intros phi; apply csem_plam; apply csem_true; exact I).
  apply csem_idpair; [exact csem_id_true | split; apply CartesianInterval_Conj.Entailment.E_hyp; left; reflexivity
    | apply Hp | apply Hp].
Qed.
