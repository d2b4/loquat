(** The identity types' eliminator at a constant pair in C5's
    completeness model: [idJ_pair] typed at [Γ] from its data, as the
    guarded judgment of NbeSemGuardWk.v at the pair's path
    ([csem_idJ_pair_ty]), and [J] at a pair [(α, p)] equal to it, the
    computation rule (Typing.v's [E_idJ_pair]; [csem_idJ_pair]). At
    each stage [σ], [idJ] reads [idJ_under] at the environment consing
    the pair's path shifted to [σ] (NbeIdJPair.v's [rcof_idJ_pair]),
    with the pair's cofibration and the stage moved into the terms;
    there the lifted substitution under the path and the one consing
    [p] are guarded alike (NbeSemGuardUp.v's [cgsub_up_l]), so the
    guarded judgment relates it to the shift of [idJ_pair], and
    [cper_glue] relates [idJ] to [idJ_pair]. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSumrecInj.v
    ([csem_sumrec_inj]) for the rule's shape and NbeSemNatrecStage.v
    ([cper_cnatrec_succ]) for the gluing at each stage. C4 has no
    [idJ].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeCofSumId Typing IdentityLaws NbeSemGuardWk NbeIdJPair NbeSemGuardUp
  EvalSimilar NbeKanUCong NbeKanValid.
Import ListNotations.

(** * Substitution laws of [idJ_under] *)

Lemma tm_subst1_idJ_under p A C c a : tm_subst1 p (idJ_under A C c a) = idJ_pair A C c a p.
Proof.
  unfold tm_subst1, idJ_under; rewrite tm_subst_idJ_pair, ty_subst_ren, tm_subst_ren, ty_subst_ren.
  cbn [tm_subst scons]; f_equal;
    [rewrite <- (ty_subst_id A) at 2 | rewrite <- (ty_subst_id C) at 2 | rewrite <- (tm_subst_id c) at 2];
    first [apply ty_subst_ext | apply tm_subst_ext]; intros [| n]; reflexivity.
Qed.

Lemma ty_subst1_idJ_under p a0 a C :
  ty_subst1 p (ty_subst1 (pair (tm_ren S a0) (idpair a (var 0))) (ty_ren (up_ren S) C))
  = ty_subst1 (pair a0 (idpair a p)) C.
Proof.
  unfold ty_subst1; rewrite ty_subst_ren, ty_subst_comp; apply ty_subst_ext; intros [| n];
    cbn [tm_subst scons up_ren]; [| reflexivity].
  rewrite tm_subst_ren; f_equal; rewrite <- (tm_subst_id a0) at 2; apply tm_subst_ext; intros [| n]; reflexivity.
Qed.

Lemma ty_subst_subst1_scons tau p A : ty_subst tau (ty_subst1 p A) = ty_subst (scons (tm_subst tau p) tau) A.
Proof. unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [| n]; reflexivity. Qed.

Lemma tm_subst_subst1_scons tau p t : tm_subst tau (tm_subst1 p t) = tm_subst (scons (tm_subst tau p) tau) t.
Proof. unfold tm_subst1; rewrite tm_subst_comp; apply tm_subst_ext; intros [| n]; reflexivity. Qed.

Lemma tm_subst_up_idJ_under tau A C c a :
  tm_subst (up tau) (idJ_under A C c a)
  = idJ_under (ty_subst tau A) (ty_subst (up tau) C) (tm_subst tau c) a.
Proof.
  unfold idJ_under; rewrite tm_subst_idJ_pair; f_equal.
  - rewrite ty_subst_ren, ty_ren_subst; apply ty_subst_ext; intros n; reflexivity.
  - rewrite ty_subst_ren, ty_ren_subst; apply ty_subst_ext; intros [| n]; cbn; [reflexivity |].
    rewrite !tm_ren_comp; reflexivity.
  - rewrite tm_subst_ren, tm_ren_subst; apply tm_subst_ext; intros n; reflexivity.
Qed.

Lemma tm_dsubst_idJ_under zeta A C c a :
  tm_dsubst zeta (idJ_under A C c a)
  = idJ_under (ty_dsubst zeta A) (ty_dsubst zeta C) (tm_dsubst zeta c) (csubst zeta a).
Proof. unfold idJ_under; rewrite tm_dsubst_idJ_pair, ty_dsubst_ren, ty_dsubst_ren, tm_dsubst_ren; reflexivity. Qed.

(** * From guarded judgments to judgments at [Γ] *)

(** A judgment guarded by [α] at [k] instantiates at a term equal to
    [k] where [α] holds. *)
Lemma csem_cg_scons phi Gamma P a k p t u A :
  csem_has_ty phi Gamma p P -> csem_tm_eq (a :: phi) Gamma p k P ->
  cgsem_tm_eq phi Gamma P a k t u A ->
  csem_tm_eq phi Gamma (tm_subst1 p t) (tm_subst1 p u) (ty_subst1 p A).
Proof.
  intros Hp Hk ((_ & l & HA) & H).
  split; [split; [exact (proj1 (proj1 Hp)) | exists l] |];
    intros delta tau rho tau' rho' Hs G G' E; rewrite !ty_subst_subst1_scons; try rewrite !tm_subst_subst1_scons;
    [apply HA | apply H]; try assumption; exact (cgsub_scons _ _ _ _ _ _ _ _ _ _ _ _ Hp Hk Hk Hs G G' E).
Qed.

Lemma csem_dc_id phi Gamma t u A :
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (tm_dsubst zeta u)
     (ty_dsubst zeta A)) ->
  csem_tm_eq phi Gamma t u A.
Proof.
  intros H; specialize (H dvar).
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id,
    !tm_dsubst_id, ty_dsubst_id in H.
  exact H.
Qed.

(** * [J] at a constant pair *)

Section IdJPair.

Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (a : cof) (p : tm) (C : ty) (c : tm).

Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis KA : ckv phi Gamma A A.
Hypothesis H0 : forall zeta,
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0) (ty_dsubst zeta A).
Hypothesis H1 : forall zeta,
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A).
Hypothesis Hp : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta p)
  (ty_dsubst zeta (TPath (ty_dshift A) a0 a1)).
Hypothesis Hk : forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma) (tm_dsubst zeta p)
  (tm_dsubst zeta (plam (tm_dshift a0))) (ty_dsubst zeta (TPath (ty_dshift A) a0 a1)).
Hypothesis KC : ckv phi (singleton A a1 :: Gamma) C C.
Hypothesis Hc : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta c)
  (ty_dsubst zeta (ty_subst1 (pair a1 (trefl a1)) C)).

Local Notation PT := (TPath (ty_dshift A) a0 a1).
Local Notation kg := (plam (tm_dshift a0)).
Local Notation T := (ty_subst1 (pair a0 (idpair a p)) C).
Local Notation T' := (ty_subst1 (pair (tm_ren S a0) (idpair a (var 0))) (ty_ren (up_ren S) C)).

Let J := cgsem_idJ_under _ _ _ _ _ a _ _ HU KA H0 H1 KC Hc.
Let Hp0 := csem_dc_id _ _ _ _ _ Hp.
Let Hk0 := csem_dc_id _ _ _ _ _ Hk.

(** [idJ_pair] typed at [Γ]. *)
Theorem csem_idJ_pair_ty : csem_has_ty phi Gamma (idJ_pair A C c a p) T.
Proof.
  pose proof (csem_cg_scons _ _ _ _ _ _ _ _ _ Hp0 Hk0 J) as HR.
  rewrite tm_subst1_idJ_under, ty_subst1_idJ_under in HR; exact HR.
Qed.

(** At each stage, [J] at the pair reads [idJ_under], related to the
    shift of [idJ_pair]. *)
Lemma idJ_pair_stage delta tau rho sigma : csat delta phi -> cereg rho -> csub_per Gamma delta tau rho tau rho ->
  exists x, cper (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta) x
      (comp_shift sigma (ceval (tm_subst tau (idJ_pair A C c a p)) rho delta)) /\
    rcof (fun m => ceval (tm_subst tau (idJ A C c (idpair a p))) rho delta m sigma) (fun m => x m dvar).
Proof.
  intros Hs G E.
  pose proof (proj1 (proj1 Hp0)) as HG.
  set (U := ceval (idpair a (tm_subst tau p)) rho delta).
  set (D := dcomp sigma delta); set (rs := cenv_shift sigma rho).
  set (w := cidpath (comp_shift sigma U)).
  set (X := idJ_under (ty_subst tau A) (ty_subst (up tau) C) (tm_subst tau c) a).
  exists (ceval (tm_dsubst D X) (ccons w rs) dvar); split.
  2: { unfold X, D; rewrite tm_dsubst_idJ_under.
       replace (csubst (dcomp sigma delta) a) with (csubst (dcomp (dcomp dvar sigma) delta) a)
         by (rewrite <- (csubst_conj_sim sigma (dcomp sigma delta) delta a (seq_refl _)); symmetry;
             apply csubst_conj_sim, seq_sym, seq_dcomp_id).
       cbn [tm_subst]; exact (rcof_idJ_pair _ _ _ _ _ _ _ _ G (idpair_reads _ _ _ _ _)). }
  (* The pair's path at the stage, and where [α] holds. *)
  assert (Gs : cereg rs) by apply cereg_shift, G.
  assert (Hsd : csat D phi) by apply csat_comp, Hs.
  assert (Es : csub_per Gamma D tau rs tau rs) by exact (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G E).
  assert (RU : creg U) by apply creg_eval, G.
  assert (Rw : creg w) by apply creg_idpath, creg_shift, RU.
  assert (Hw : cper (ty_subst tau PT) rs D w (ceval (tm_subst tau p) rs D)).
  { pose proof (proj2 Hp0 _ _ _ _ _ Hs G G E) as P0.
    pose proof (cper_l_ccof _ _ _ _ _ _ G (creg_idpath _ RU)
      (ccof_sym _ _ (ccof_eval_idpath a _ rho delta G)) P0) as P1.
    exact (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_shift_eval sigma _ rho delta G)
      (cper_shift _ _ _ _ _ sigma G P1)). }
  assert (Hg : forall s', csat (dcomp s' D) [a] ->
    cper (ty_subst tau PT) (cenv_shift s' rs) (dcomp s' D) (comp_shift s' w)
      (ceval (tm_subst tau kg) (cenv_shift s' rs) (dcomp s' D))).
  { intros s' Ha; assert (Gs' : cereg (cenv_shift s' rs)) by apply cereg_shift, Gs.
    assert (Hsa : csat (dcomp s' D) (a :: phi))
      by (apply csat_cons; [exact (csat_comp _ _ _ Hsd) | apply Ha; left; reflexivity]).
    pose proof (csem_shift _ _ _ _ _ _ _ s' HG Hsd Gs Gs Es) as Es'.
    exact (cper_trans _ _ _ _ _ _ Gs'
      (cper_r_eq _ _ _ _ _ _ Gs' (creg_eval _ _ _ Gs') (comp_eq_shift_eval s' _ rs D Gs)
        (cper_shift _ _ _ _ _ s' Gs Hw))
      (proj2 Hk0 _ _ _ _ _ Hsa Gs' Gs' Es')). }
  (* The guarded judgment at the lifted substitution under the path. *)
  pose proof (cgsub_up_l _ _ _ _ _ p _ _ _ _ _ w HG Hk0 Hsd Gs Gs Rw Es Hw Hg) as Sub.
  assert (Gw : cereg (ccons w rs)) by (apply cereg_ccons; assumption).
  pose proof (proj2 J _ _ _ _ _ Hsd Gw Gs Sub) as JR.
  destruct (proj1 J) as (_ & l' & HJ).
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gw Gs (HJ _ _ _ _ _ Hsd Gw Gs Sub)) JR) as JR'.
  rewrite <- ty_subst_subst1_scons, <- tm_subst_subst1_scons, ty_subst1_idJ_under, tm_subst1_idJ_under,
    tm_subst_up_idJ_under in JR'; fold X in JR'.
  refine (cper_r_eq _ _ _ _ _ _ Gs (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_shift_eval sigma _ rho delta G)) _).
  refine (cper_l_sim _ _ _ (ceval X (ccons w rs) (dcomp dvar D)) _ _ Gs (creg_eval _ _ _ Gw)
    (fun m => eval_dsubst_sim m X D _ dvar) _).
  exact (cper_l_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gw)
    (comp_eq_eval X _ _ _ _ (ceenv_refl _) (seq_sym _ _ (dcomp_id_l D))) JR').
Qed.

(** [J] at a pair equals [idJ_pair] ([E_idJ_pair]). *)
Theorem csem_idJ_pair : csem_tm_eq phi Gamma (idJ A C c (idpair a p)) (idJ_pair A C c a p) T.
Proof.
  pose proof csem_idJ_pair_ty as HR; split; [exact (proj1 HR) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hp0)) Hs) G G' E) as El.
  refine (cper_trans _ _ _ _ (ceval (tm_subst tau (idJ_pair A C c a p)) rho delta) _ G _
    (proj2 HR _ _ _ _ _ Hs G G' E)).
  destruct (proj1 HR) as (_ & l & HT).
  apply (cper_glue l _ _ _ _ _ G (HT _ _ _ _ _ Hs G G El) (creg_eval _ _ _ G) (proj2 HR _ _ _ _ _ Hs G G El)).
  intros sigma; destruct (idJ_pair_stage _ _ _ sigma Hs G El) as (x & Hx & Hr).
  exists x; split; [exact Hx | left; exact Hr].
Qed.

End IdJPair.
