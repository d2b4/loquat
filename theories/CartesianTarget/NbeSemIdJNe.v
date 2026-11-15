(** The identity types' eliminator in C5's completeness model where
    both scrutinees read one neutral at a stage: both [idJ]s read there
    the neutral [idJ] of the common readbacks of the endpoints' type,
    the motive and the base case ([idJ_stage_ne]), the case of a
    neutral of [idJ]'s congruence. Each side reads back its motive
    under the variable reflected at the singleton over its neutral's
    right end, and its base case under the pair of that end and its
    reflexivity; NbeIdJVar.v relates each to the one over the identity
    type's own right end, so the two sides' are related and read back
    alike. The neutral [idJ] reflects its motive under the pair of its
    neutral's left end and the scrutinee, related to the pair of the
    identity type's left end and the scrutinee, so its closure is the
    motive's instance at the left scrutinee. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSumrecNe.v
    ([sumrec_stage_ne]), whose neutral is at a sum and whose branches
    read back under the variables reflected at its parts. C4 has no
    identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Typing NbeNeIdJ NbeNeSumrec NbeKanFill NbeRegularRead NbeSemEquiv
  NbeRenLaws NbeIdJVar.

(** The variable [vsing] reflects, as a computation: the motive reads
    back under it as under the reflection of the variable at the
    singleton. *)
Lemma crbty_vsing X A rs ds a T :
  crbty X (ccons (creflect (singleton (ty_ren S (ty_dsubst ds A)) (var 0)) (ccons (cren S a) (cenv_ren S rs)) dvar
                    (var 0)) (cenv_ren S rs)) ds T ->
  crbty X (ccons (fun m => vsing m A (cat rs m) ds (a m)) (cenv_ren S rs)) ds T.
Proof.
  intros (m & Em); exists m; revert Em; apply readback_ty_le; [constructor | | apply seq_refl].
  intros [| j] s; [| apply rle_refl].
  unfold vsing; apply vreflect_le; [constructor | | apply seq_refl].
  intros [| k] s'; apply rle_refl.
Qed.

(** * Both scrutinees at one neutral *)

Section Ne.

Variables (phi : list cof) (Gamma : list ty) (A A' : ty) (a0 a1 : tm) (C C' : ty) (c c' u u' : tm) (lA lC : nat).
Hypotheses (HA : csem_ty_lvl phi Gamma lA A A') (HAe : csem_ty_eq phi Gamma A A').
Hypothesis H1 : forall zeta,
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A).
Hypotheses (HC : csem_ty_lvl phi (singleton A a1 :: Gamma) lC C C')
  (HCl : csem_ty_lvl phi (singleton A a1 :: Gamma) lC C C)
  (Hc : csem_tm_eq phi Gamma c c' (ty_subst1 (pair a1 (trefl a1)) C))
  (Hu : csem_tm_eq phi Gamma u u' (TId A a0 a1)).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : csat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation M := (ty_subst tau (ty_subst1 (pair a0 u) C)).
Local Notation b := (ceval (tm_subst tau u) rho delta).
Local Notation b' := (ceval (tm_subst tau' u') rho' delta).
Local Notation cc := (ceval (idJ (ty_subst tau A) (ty_subst (up tau) C) (tm_subst tau c) (tm_subst tau u)) rho delta).
Local Notation cc' :=
  (ceval (idJ (ty_subst tau' A') (ty_subst (up tau') C') (tm_subst tau' c') (tm_subst tau' u')) rho' delta).

(** Where both scrutinees read the neutral [e] at the stage [σ], both
    [idJ]s read the neutral [idJ] of the common readbacks of the
    endpoints' type, the motive and the base case. *)
Lemma idJ_stage_ne sigma e m1 A1 a01 a11 N1 d1 m1' A1' a01' a11' N1' d1' :
  b m1 (dcomp dvar sigma) = RNe (TId A1 a01 a11) N1 d1 e ->
  b' m1' (dcomp dvar sigma) = RNe (TId A1' a01' a11') N1' d1' e ->
  exists e', nterm e' /\
    cneu lC (uels lC) M (cenv_shift sigma rho) (dcomp sigma delta) cc sigma e' /\
    cneu lC (uels lC) M (cenv_shift sigma rho) (dcomp sigma delta) cc' sigma e'.
Proof.
  intros Eb Eb'.
  pose proof (proj1 (proj1 Hu)) as HG.
  pose proof (proj2 Hu delta tau rho tau' rho' Hs G G' E) as Hx; cbn [ty_subst] in Hx.
  pose proof (cper_refl _ _ _ _ _ G Hx) as Hbb; pose proof (cper_refl_r _ _ _ _ _ G Hx) as Hb'b'.
  set (N := cne_env b (dcomp dvar sigma)); set (N' := cne_env b' (dcomp dvar sigma)).
  assert (GN : cereg N) by (apply cereg_cne, creg_eval, G).
  assert (GN' : cereg N') by (apply cereg_cne, creg_eval, G').
  set (rs := cenv_shift sigma rho); set (rs' := cenv_shift sigma rho'); set (ds := dcomp sigma delta).
  pose proof (csat_comp _ sigma _ Hs) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1. pose proof (cereg_shift sigma _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G' E) as E1.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs1) G1 G1' E1) as E1l.
  destruct (csem_kripke _ _ _ _ _ _ _ S sigma HG Hs G G' E) as (Hs2 & G2 & G2' & E2).
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs2) G2 G2' E2) as E2l.
  (* The neutrals' ends, related to the identity type's. *)
  pose proof (id_end0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ true G Hbb Eb) as P0.
  pose proof (id_end0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ false G Hbb Eb) as P1.
  pose proof (id_end0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ true G Hb'b' Eb') as P0'.
  pose proof (id_end0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ false G Hb'b' Eb') as P1'.
  pose proof (id_end_part0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ S false G Hbb Eb) as P1S.
  pose proof (id_end_part0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ S false G Hb'b' Eb') as P1S'.
  cbv iota in P0, P1, P0', P1', P1S, P1S'. fold N N' rs rs' ds in P0, P1, P0', P1', P1S, P1S'.
  set (a0N := ceval a01 N d1) in *; set (a1N := ceval a11 N d1) in *;
    set (a0N' := ceval a01' N' d1') in *; set (a1N' := ceval a11' N' d1') in *.
  apply (cper_l_eq _ _ _ _ (cren S a1N)) in P1S;
    [| exact G2 | apply creg_ren, creg_eval, GN | apply comp_eq_sym, comp_eq_ren_eval].
  apply (cper_l_eq _ _ _ _ (cren S a1N')) in P1S';
    [| exact G2 | apply creg_ren, creg_eval, GN' | apply comp_eq_sym, comp_eq_ren_eval].
  (* The endpoints' type, and the motive under the singletons'
     variables, read back alike. *)
  destruct (cteq_crbty _ _ _ _ _ _ _ G1 G1' (HA _ _ _ _ _ Hs1 G1 G1' E1)) as (TA & HTA & HTA').
  pose proof (cper_sing_reflect _ _ _ _ H1 _ _ _ Hs2 G2 E2l A tau _ _ _ (csem_ty_wf_l _ _ _ _ HAe) G2 E2l P1S
    (cper_refl _ _ _ _ _ G2 P1S)) as V.
  pose proof (cper_sing_reflect _ _ _ _ H1 _ _ _ Hs2 G2 E2l A' tau' _ _ _ HAe G2' E2 P1S
    (cper_trans _ _ _ _ _ _ G2 P1S (cper_sym _ _ _ _ _ G2 P1S'))) as V'.
  pose proof (cper_trans _ _ _ _ _ _ G2 (cper_sym _ _ _ _ _ G2 V) V') as VV.
  destruct (cteq_crbty _ _ _ _ _ _ _ (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ VV)) G2)
              (cereg_ccons _ _ (proj2 (cper_reg _ _ _ _ _ VV)) G2')
              (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs2 G2 G2' E2 VV)) as (TC & HT & HT').
  apply crbty_vsing in HT, HT'.
  (* The base cases read back alike, at the motive under the pairs of
     the right ends and their reflexivity. *)
  pose proof (cper_pair_refl _ _ _ _ H1 _ _ _ Hs1 G1 E1l _ _ _ _ G1' E1 P1
    (cper_trans _ _ _ _ _ _ G1 P1 (cper_sym _ _ _ _ _ G1 P1'))) as QQ.
  pose proof (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l (cper_pair_refl_end _ _ _ _ H1 _ _ _ Hs1 G1 E1l _ P1))
    as Tb.
  pose proof (proj2 Hc _ _ _ _ _ Hs1 G1 G1' E1) as Pc.
  pose proof (cper_reg _ _ _ _ _ QQ) as (RQ & RQ').
  pose proof (cereg_ccons _ _ RQ G1) as GQ. pose proof (cereg_ccons _ _ RQ' G1') as GQ'.
  replace (ty_subst tau (ty_subst1 (pair a1 (trefl a1)) C))
    with (ty_subst (scons (tm_subst tau (pair a1 (trefl a1))) tau) C) in Pc
    by (unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [| n]; reflexivity).
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ GQ G1 Tb)) in Pc.
  destruct (cper_crb _ _ _ _ _ _ _ _ _ GQ GQ' (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1 QQ) Pc)
    as (tc & Hc1 & Hc2).
  (* The motive under the pairs [idJ] reflects under, equal to its
     instance at the left scrutinee. *)
  pose proof (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (comp_eq_shift_eval sigma (tm_subst tau u) rho delta G)
                (cper_shift _ _ _ _ _ sigma G Hbb)) as Xs.
  pose proof (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (comp_eq_shift_eval sigma (tm_subst tau u) rho delta G)
                (cper_shift _ _ _ _ _ sigma G (cper_sym _ _ _ _ _ G Hx))) as Xs'.
  pose proof (cper_cjpair _ _ _ _ _ H1 _ _ _ Hs1 G1 E1l _ _ u P0 Xs) as J.
  pose proof (cper_cjpair _ _ _ _ _ H1 _ _ _ Hs1 G1 E1l _ _ u P0' Xs') as J'.
  replace M with (ty_subst (scons (tm_subst tau (pair a0 u)) tau) C)
    by (unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [| n]; reflexivity).
  pose proof (cper_reg _ _ _ _ _ J) as (RJ & _). pose proof (cper_reg _ _ _ _ _ J') as (RJ' & _).
  pose proof (cereg_ccons _ _ RJ G1) as GJ. pose proof (cereg_ccons _ _ RJ' G1') as GJ'.
  pose proof (cteq_sym _ _ _ _ _ _ _ GJ G1 (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l J)) as Te.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ G1 GJ GJ' Te
    (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1
       (cper_trans _ _ _ _ _ _ G1 J (cper_sym _ _ _ _ _ G1 J')))) as Te'.
  exists (idJ TA TC tc e); split; [split; [intros [H | [H | [H | [H | (? & H)]]]]; discriminate
                                         | intros [H | (? & H)]; discriminate] | split].
  - refine (cneu_idJ _ _ _ _ _ _ _ A1 a01 a11 N d1 e TA TC tc G GN _ HTA HT Hc1 _ _ _ _ Te).
    exists m1; intros m Hm; exact (cne_reads _ _ _ _ _ _ _ (proj1 (creg_eval _ _ _ G)) Eb m Hm).
  - refine (cneu_idJ _ _ _ _ _ _ _ A1' a01' a11' N' d1' e TA TC tc G' GN' _ HTA' HT' Hc2 _ _ _ _ Te').
    exists m1'; intros m Hm; exact (cne_reads _ _ _ _ _ _ _ (proj1 (creg_eval _ _ _ G')) Eb' m Hm).
Qed.

End Ne.
