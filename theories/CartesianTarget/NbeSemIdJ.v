(** The semantic rule of the identity types' eliminator in C5's
    completeness model: congruence ([csem_idJ]), which with equal sides
    is its typing rule. At each stage both scrutinees read pairs, where
    the [idJ]s are related through the guarded instance at the read
    path (NbeSemIdJStage.v), or one neutral, where both read the
    neutral [idJ] of common readbacks (NbeSemIdJNe.v), so reflection
    relates them ([cper_reflect]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSumrec.v
    ([csem_sumrec]), whose scrutinee reads an injection or a neutral at
    each stage where [idJ]'s reads a pair or a neutral at an identity
    type. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith List.
From Loquat.CartesianTarget Require Import NbeSemIdJStage NbeSemIdJNe NbeSemSumrec NbeSemSigma
  NbeSemGuardSigma NbeKanIdLaws NbeSemEquiv NbeSemIdJPair ScontrTyping NbeKanUCong NbeSemIdJRefl.

(** The pair of an endpoint and an element of the identity type, an
    element of the singleton. *)
Lemma csem_pair_singleton phi Gamma A a0 a1 u u' :
  csem_wf_ty phi Gamma A -> csem_has_ty phi Gamma a0 A -> csem_has_ty phi Gamma a1 A ->
  csem_tm_eq phi Gamma u u' (TId A a0 a1) ->
  csem_tm_eq phi Gamma (pair a0 u) (pair a0 u') (singleton A a1).
Proof.
  intros HA H0 H1 Hu; unfold singleton.
  apply csem_pair; [exact HA | exact (csem_singleton_fam _ _ _ _ HA H1) | exact H0 |].
  rewrite singleton_fam_subst; exact Hu.
Qed.

(** Congruence: related endpoints' types, motives, base cases and
    scrutinees give related [idJ]s, at the motive's instance at the
    pair of the left endpoint and the left scrutinee. *)
Theorem csem_idJ phi Gamma A A' a0 a1 C C' c c' u u' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv phi Gamma A A' ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0) (ty_dsubst zeta A)) ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A)) ->
  ckv phi (singleton A a1 :: Gamma) C C' ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta c) (tm_dsubst zeta c')
     (ty_dsubst zeta (ty_subst1 (pair a1 (trefl a1)) C))) ->
  csem_tm_eq phi Gamma u u' (TId A a0 a1) ->
  csem_tm_eq phi Gamma (idJ A C c u) (idJ A' C' c' u') (ty_subst1 (pair a0 u) C).
Proof.
  intros HU KA H0 H1 KC Hc Hu.
  pose proof (csv_id _ _ _ _ (ckv_csv _ _ _ _ KA)) as HAe.
  pose proof (csv_id _ _ _ _ (ckv_csv _ _ _ _ KC)) as HC.
  pose proof (H0 dvar) as H00; rewrite map_csubst_id, dctx_id, tm_dsubst_id, ty_dsubst_id in H00.
  pose proof (H1 dvar) as H10; rewrite map_csubst_id, dctx_id, tm_dsubst_id, ty_dsubst_id in H10.
  pose proof (Hc dvar) as Hc0; rewrite map_csubst_id, dctx_id, !tm_dsubst_id, ty_dsubst_id in Hc0.
  destruct (proj2 HAe) as (lA & HA).
  destruct (proj2 HC) as (l1 & HC1); destruct (proj2 (csem_ty_wf_l _ _ _ _ HC)) as (l2 & HC2).
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_l _ _) HC1) as HCm.
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_r _ _) HC2) as HCl.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  pose proof (csem_tm_trans _ _ _ _ _ _ (csem_tm_sym _ _ _ _ _ Hu) Hu) as Hu'.
  pose proof (csem_pair_singleton _ _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HAe) H00 H10 Huu) as Hp.
  pose proof (proj1 (proj1 Hu)) as HG.
  split; [exact (csem_wf_subst1 _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HC) Hp) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as El.
  pose proof (csub_per_refl_r _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as Er.
  cbn [tm_subst].
  apply (cper_reflect (Nat.max l1 l2)); [exact G | | apply creg_eval, G | apply creg_eval, G' |].
  { rewrite ty_subst_subst1_scons.
    exact (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs G G El (proj2 Hp _ _ _ _ _ Hs G G El)). }
  intros sigma.
  pose proof (proj2 Hu delta tau rho tau' rho' Hs G G' E) as Hx; cbn [ty_subst] in Hx.
  pose proof Hx as (k & R & D & _).
  destruct (proj1 (cper_id_iff _ _ _ _ _ _ _ _ _ G D) Hx) as (_ & _ & Sx & _).
  destruct (Sx (fun n => n) sigma) as (St & St' & [(cf & cf' & X & X' & _) | (e & Ne & Ne')]).
  - (* Pairs: through the guarded instance, at the stage. *)
    right.
    pose proof (cereg_shift sigma _ G) as G1; pose proof (cereg_shift sigma _ G') as G1'.
    pose proof (csat_comp _ sigma _ Hs) as Hs1.
    pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G' E) as E1.
    pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hs G' G' Er) as E1'.
    pose proof (proj2 Hu _ _ _ _ _ Hs1 G1 G1' E1) as P.
    pose proof (proj2 Hu' _ _ _ _ _ Hs1 G1' G1' E1') as P'.
    assert (X1 : cidp (ceval (tm_subst tau u) (cenv_shift sigma rho) (dcomp sigma delta)) cf).
    { refine (cidp_ext _ _ _ _ X); intros m s.
      exact (comp_eq_trans _ _ _ (fun m0 s0 => rd_ren_id _) (comp_eq_shift_eval sigma _ rho delta G) m s). }
    refine (cper_ext _ _ _ _ _ _ _ G1 (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))
              (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G')) (creg_shift _ _ (creg_eval _ _ _ G))
              (creg_shift _ _ (creg_eval _ _ _ G')) _).
    exact (cper_idJ_stage phi Gamma A A' a0 a1 C C' c c' u u' HU KA H0 H1 KC Hc _ _ _ _ _ cf
             Hs1 G1 G1' E1 P P' X1).
  - (* One neutral. *)
    left.
    destruct Ne as (m1 & A1 & a01 & a11 & N1 & d1 & Eb);
      destruct Ne' as (m1' & A1' & a01' & a11' & N1' & d1' & Eb').
    cbn [cren comp_shift vren vshift] in Eb, Eb'.
    destruct (rd_ren_id_ne _ _ _ _ _ Eb) as (N0 & Eb0); destruct (rd_ren_id_ne _ _ _ _ _ Eb') as (N0' & Eb0').
    exact (idJ_stage_ne phi Gamma A A' a0 a1 C C' c c' u u' lA (Nat.max l1 l2) HA HAe H1 HCm HCl Hc0 Hu
             delta tau tau' rho rho' Hs G G' E sigma e _ _ _ _ _ _ _ _ _ _ _ _ Eb0 Eb0').
Qed.

(** * Examples *)

(** At the empty context, [true] and its reflexivity pair into the
    singleton at [true], the motive's argument at [idJ]'s base case. *)
Example csem_pair_singleton_true : csem_has_ty nil nil (pair ttrue (trefl ttrue)) (singleton TBool ttrue).
Proof.
  assert (H0 : csem_ctx nil nil) by apply csem_ctx_nil.
  assert (HT : csem_has_ty nil nil ttrue TBool) by (apply csem_true, H0).
  apply csem_pair_singleton; [apply csem_bool, H0 | exact HT | exact HT | exact csem_trefl_true].
Qed.
