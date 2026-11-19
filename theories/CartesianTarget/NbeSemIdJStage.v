(** The identity types' eliminator in C5's completeness model at a
    stage where both scrutinees read pairs: there related [idJ]s are
    related, at the motive's instance at the left scrutinee
    ([cper_idJ_stage]), the case of a pair of [J]'s congruence
    ([E_idJ]). The guarded judgment of NbeSemGuardWk.v
    ([cgsem_idJ_under_cong]), taken at the stage's context with
    NbeSemIdJRead.v's substitutions and typed by its
    [cteq_read_motive], relates the guarded instances of [idJ_under] at
    the two read paths, at any cofibrations equivalent to the read ones
    ([cper_idJ_read]; the equivalence becomes equality under [φ] by
    [entails_complete]). At each later stage each [idJ] reads its
    guarded instance there (NbeIdJPair.v's [rcof_idJ_pair]), at the
    cofibration it reads then, which is equivalent to the shifted one,
    so [cper_glue] relates both [idJ]s to the right instance, as it is
    related to the left one ([cper_idJ_meet]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemIdJPair.v
    ([idJ_pair_stage], [csem_idJ_pair]), which glues [J] at a constant
    pair, and NbeSemSumrecBranch.v ([sumrec_inj]), the case of an
    injection of [sumrec]'s congruence. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Typing EvalSimilar NbeSemIdJPair NbeIdPart NbeKanLine NbeSemIdJRead
  NbeSemGuardWk NbeIdJPair NbeKanUCong NbeKanPair.

(** * Substitution laws *)

(** [idJ_under] under the lifted substitution moved by [δ]. *)
Lemma tm_subst_up_idJ_under_dc delta tau A C c a :
  tm_subst (up (fun n => tm_dsubst delta (tau n)))
    (idJ_under (ty_dsubst delta A) (ty_dsubst delta C) (tm_dsubst delta c) a)
  = idJ_under (ty_dsubst delta (ty_subst tau A)) (ty_dsubst delta (ty_subst (up tau) C))
      (tm_dsubst delta (tm_subst tau c)) a.
Proof.
  rewrite tm_subst_up_idJ_under, !ty_dsubst_subst, tm_dsubst_subst; f_equal.
  apply ty_subst_ext; intros [| n]; cbn; [reflexivity |]. rewrite tm_dsubst_ren; reflexivity.
Qed.

(** * Readings at later stages *)

(** A computation that reads a pair at a stage reads it from some fuel
    on. *)
Lemma cidp_reads c s cf : creg c -> cidp (comp_shift s c) cf ->
  exists m0, forall m, m0 <= m -> exists w, c m (dcomp dvar s) = RIdPair cf w.
Proof.
  intros (Mc & _) (m0 & p & H); exists m0; intros m Hm.
  pose proof (Mc m0 m Hm (dcomp dvar s)) as L.
  change (c m0 (dcomp dvar s) = RIdPair cf p) in H; rewrite H in L.
  exact (ridpair_le _ _ _ L).
Qed.

(** A guarded instance shifted to a later stage [s] is the instance at
    the stage after [s], its cofibration moved by [s]. *)
Lemma cper_shift_idJ_under X E D x s delta A C c a w rho : cereg E -> cereg rho -> creg w ->
  cper X E D x (ceval (idJ_under (ty_dsubst (dcomp s delta) A) (ty_dsubst (dcomp s delta) C)
                         (tm_dsubst (dcomp s delta) c) (csubst s a))
                 (ccons (comp_shift s w) (cenv_shift s rho)) dvar) ->
  cper X E D x (comp_shift s (ceval (idJ_under (ty_dsubst delta A) (ty_dsubst delta C) (tm_dsubst delta c) a)
                                (ccons w rho) dvar)).
Proof.
  intros GE G Rw H.
  set (T := idJ_under (ty_dsubst delta A) (ty_dsubst delta C) (tm_dsubst delta c) a).
  assert (Gw : cereg (ccons w rho)) by (apply cereg_ccons; assumption).
  assert (G2 : cereg (ccons (comp_shift s w) (cenv_shift s rho)))
    by (apply cereg_ccons; [apply creg_shift, Rw | apply cereg_shift, G]).
  replace (idJ_under _ _ _ (csubst s a)) with (tm_dsubst s T) in H
    by (unfold T; rewrite tm_dsubst_idJ_under, !ty_dsubst_comp, tm_dsubst_comp; reflexivity).
  pose proof (cper_reg _ _ _ _ _ H) as (Rx & _).
  apply (cper_csim_r _ _ _ _ _ x (ceval T (ccons (comp_shift s w) (cenv_shift s rho)) (dcomp dvar s)) GE Rx
    (creg_eval _ _ _ G2) (NbeSimClo.csim_refl _) (fun m => eval_dsubst_sim m T s _ dvar)) in H.
  refine (cper_r_eq _ _ _ _ _ _ GE (creg_shift _ _ (creg_eval _ _ _ Gw)) _ H).
  refine (comp_eq_trans _ _ _ (comp_eq_eval T _ _ _ _ (ceenv_sym _ _ (ceenv_shift_ccons s w rho)) _)
    (comp_eq_sym _ _ (comp_eq_shift_eval s T _ dvar Gw))).
  exact (seq_trans _ _ _ (dcomp_id_l s) (fun n => eq_refl)).
Qed.

(** * The guarded instances, and [idJ] at them *)

Section Core.

Variables (phi : list cof) (Gamma : list ty) (A A' : ty) (a0 a1 : tm) (C C' : ty) (c c' u u' : tm).
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis KA : ckp phi Gamma A A'.
Hypothesis H0 : forall zeta,
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0) (ty_dsubst zeta A).
Hypothesis H1 : forall zeta,
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A).
Hypothesis KC : ckp phi (singleton A a1 :: Gamma) C C'.
Hypothesis Hc : forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta c) (tm_dsubst zeta c')
  (ty_dsubst zeta (ty_subst1 (pair a1 (trefl a1)) C)).

(** The guarded instances at the two read paths, at cofibrations
    equivalent to the read ones, are related at the motive's instance
    at the left scrutinee. *)
Lemma cper_idJ_read delta tau rho tau' rho' x x' cf a' :
  csat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau (TId A a0 a1)) rho delta x x' -> cper (ty_subst tau' (TId A a0 a1)) rho' delta x' x' ->
  cper (ty_subst tau (TId A a0 a1)) rho delta x (ceval (tm_subst tau u) rho delta) ->
  cidp x cf -> NbeIdHead.cof_iff cf a' ->
  cper (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta
    (ceval (idJ_under (ty_dsubst delta (ty_subst tau A)) (ty_dsubst delta (ty_subst (up tau) C))
              (tm_dsubst delta (tm_subst tau c)) cf) (ccons (cidpath x) rho) dvar)
    (ceval (idJ_under (ty_dsubst delta (ty_subst tau' A')) (ty_dsubst delta (ty_subst (up tau') C'))
              (tm_dsubst delta (tm_subst tau' c')) a') (ccons (cidpath x') rho') dvar).
Proof.
  intros Hs G G' E P P' Pu X Ecf.
  (* The guarded judgment at the stage's context, at the two cofibrations. *)
  pose proof (ckp_dsubst delta phi Gamma A A' KA) as KA'.
  pose proof (ckp_dsubst delta _ _ C C' KC) as KC'; cbn [map] in KC'; rewrite TypingLaws.ty_dsubst_singleton in KC'.
  assert (Ea : cof_eq (map (csubst delta) phi) cf a')
    by (split; apply entails_complete; intros s Hs'; apply Ecf, Hs'; left; reflexivity).
  assert (Hc' : forall zeta, csem_tm_eq (map (csubst zeta) (map (csubst delta) phi)) (dctx zeta (dctx delta Gamma))
     (tm_dsubst zeta (tm_dsubst delta c)) (tm_dsubst zeta (tm_dsubst delta c'))
     (ty_dsubst zeta (ty_subst1 (pair (tm_dsubst delta a1) (trefl (tm_dsubst delta a1))) (ty_dsubst delta C)))).
  { intros zeta; specialize (Hc (fun n => dsubst zeta (delta n))).
    replace (ty_subst1 (pair (tm_dsubst delta a1) (trefl (tm_dsubst delta a1))) (ty_dsubst delta C))
      with (ty_dsubst delta (ty_subst1 (pair a1 (trefl a1)) C))
      by (rewrite ty_dsubst_subst1; cbn [tm_dsubst]; rewrite IdentityLaws.tm_dsubst_trefl; reflexivity).
    rewrite !map_map, (map_ext _ _ (csubst_comp zeta delta)), (map_ext _ _ (fun B => ty_dsubst_comp B zeta delta)),
      !tm_dsubst_comp, !ty_dsubst_comp.
    exact Hc. }
  pose proof (cgsem_idJ_under_cong _ _ _ _ _ _ _ _ _ _ _ _ HU KA' (csem_has_ty_dc_dsubst delta _ _ _ _ H0)
    (csem_has_ty_dc_dsubst delta _ _ _ _ H1) Ea KC' Hc') as J.
  (* At the substitutions lifted under the read paths. *)
  pose proof (proj1 (proj1 (H0 dvar))) as HG0.
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id in HG0.
  pose proof (cgsub_read _ _ _ _ _ _ _ _ _ _ _ _ _ HG0 (proj1 (proj1 (H0 delta))) Hs G G' E P P' X) as Sub.
  assert (Hsd : csat dvar (map (csubst delta) phi))
    by (apply csat_map_csubst, (csat_seq delta); [apply seq_sym, dcomp_id_l | exact Hs]).
  pose proof (cper_reg _ _ _ _ _ P) as (Rx & Rx').
  assert (Gw : cereg (ccons (cidpath x) rho)) by (apply cereg_ccons; [apply creg_idpath, Rx | exact G]).
  assert (Gw' : cereg (ccons (cidpath x') rho')) by (apply cereg_ccons; [apply creg_idpath, Rx' | exact G']).
  pose proof (proj2 J _ _ _ _ _ Hsd Gw Gw' Sub) as R.
  (* Its type, the motive's instance at the scrutinee. *)
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG0 Hs) G G' E) as El.
  destruct (cteq_read_motive _ _ _ _ _ _ u _ _ _ _ cf (H0 delta) (H1 delta)
    (csem_ty_wf_l _ _ _ _ (ckp_csv _ _ _ _ KC delta)) Hs G El Pu X) as (l & T).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gw G T)) in R.
  rewrite !tm_subst_up_idJ_under_dc in R; exact R.
Qed.

(** The guarded instances at a later stage. *)
Lemma cper_idJ_read_shift delta tau rho tau' rho' s cfs a' :
  csat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau (TId A a0 a1)) rho delta (ceval (tm_subst tau u) rho delta)
    (ceval (tm_subst tau' u') rho' delta) ->
  cper (ty_subst tau' (TId A a0 a1)) rho' delta (ceval (tm_subst tau' u') rho' delta)
    (ceval (tm_subst tau' u') rho' delta) ->
  cidp (comp_shift s (ceval (tm_subst tau u) rho delta)) cfs -> NbeIdHead.cof_iff cfs a' ->
  cper (ty_subst tau (ty_subst1 (pair a0 u) C)) (cenv_shift s rho) (dcomp s delta)
    (ceval (idJ_under (ty_dsubst (dcomp s delta) (ty_subst tau A)) (ty_dsubst (dcomp s delta) (ty_subst (up tau) C))
              (tm_dsubst (dcomp s delta) (tm_subst tau c)) cfs)
       (ccons (cidpath (comp_shift s (ceval (tm_subst tau u) rho delta))) (cenv_shift s rho)) dvar)
    (ceval (idJ_under (ty_dsubst (dcomp s delta) (ty_subst tau' A')) (ty_dsubst (dcomp s delta) (ty_subst (up tau') C'))
              (tm_dsubst (dcomp s delta) (tm_subst tau' c')) a')
       (ccons (cidpath (comp_shift s (ceval (tm_subst tau' u') rho' delta))) (cenv_shift s rho')) dvar).
Proof.
  intros Hs G G' E P P' X Ecf.
  pose proof (proj1 (proj1 (H0 dvar))) as HG.
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id in HG.
  assert (Gs : cereg (cenv_shift s rho)) by apply cereg_shift, G.
  assert (Gs' : cereg (cenv_shift s rho')) by apply cereg_shift, G'.
  pose proof (cper_shift _ _ _ _ _ s G P) as Ps.
  apply (cper_idJ_read _ _ _ _ _ _ _ _ _ (csat_comp _ _ _ Hs) Gs Gs' (csem_shift _ _ _ _ _ _ _ s HG Hs G G' E) Ps
    (cper_shift _ _ _ _ _ s G' P')); [| exact X | exact Ecf].
  refine (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_shift_eval s _ rho delta G) _).
  exact (cper_refl _ _ _ _ _ Gs Ps).
Qed.

Local Notation b tau rho delta := (ceval (tm_subst tau u) rho delta).
Local Notation b' tau' rho' delta := (ceval (tm_subst tau' u') rho' delta).

(** Where the left scrutinee reads a pair, both [idJ]s and the left
    guarded instance are related to one computation, the right guarded
    instance. *)
Lemma cper_idJ_meet delta tau rho tau' rho' cf :
  csat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau (TId A a0 a1)) rho delta (b tau rho delta) (b' tau' rho' delta) ->
  cper (ty_subst tau' (TId A a0 a1)) rho' delta (b' tau' rho' delta) (b' tau' rho' delta) ->
  cidp (b tau rho delta) cf ->
  exists Y, cper (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta (ceval (tm_subst tau (idJ A C c u)) rho delta) Y /\
    cper (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta (ceval (tm_subst tau' (idJ A' C' c' u')) rho' delta) Y /\
    cper (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta
      (ceval (idJ_under (ty_dsubst delta (ty_subst tau A)) (ty_dsubst delta (ty_subst (up tau) C))
                (tm_dsubst delta (tm_subst tau c)) cf) (ccons (cidpath (b tau rho delta)) rho) dvar) Y.
Proof.
  intros Hs G G' E P P' X.
  pose proof (cper_reg _ _ _ _ _ P) as (Rb & Rb').
  destruct (cper_id_path _ _ _ _ _ _ _ _ G P X) as ((cf1 & X1 & E1) & _).
  (* The right guarded instance, related to the left one, is the target. *)
  set (Y' := ceval (idJ_under (ty_dsubst delta (ty_subst tau' A')) (ty_dsubst delta (ty_subst (up tau') C'))
              (tm_dsubst delta (tm_subst tau' c')) cf1) (ccons (cidpath (b' tau' rho' delta)) rho') dvar).
  assert (HY : cper (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta
     (ceval (idJ_under (ty_dsubst delta (ty_subst tau A)) (ty_dsubst delta (ty_subst (up tau) C))
              (tm_dsubst delta (tm_subst tau c)) cf) (ccons (cidpath (b tau rho delta)) rho) dvar) Y').
  { apply (cper_idJ_read _ _ _ _ _ _ _ _ _ Hs G G' E P P' (cper_refl _ _ _ _ _ G P) X).
    intros s0; symmetry; apply E1. }
  pose proof (cper_refl_r _ _ _ _ _ G HY) as HYY.
  pose proof HYY as (k & R & DM & _).
  (* At each later stage, both scrutinees read pairs, at cofibrations
     equivalent to the shifted ones. *)
  assert (St : forall s, exists cfs cf1s, cidp (comp_shift s (b tau rho delta)) cfs /\
      cidp (comp_shift s (b' tau' rho' delta)) cf1s /\
      NbeIdHead.cof_iff cfs (csubst s cf) /\ NbeIdHead.cof_iff cf1s (csubst s cf1)).
  { intros s.
    destruct (proj2 (proj2 (cper_id_cstab _ _ _ _ _ _ _ G (cper_refl _ _ _ _ _ G P) s)) cf X) as (cfs & Xs & Es).
    destruct (proj2 (proj2 (cper_id_cstab _ _ _ _ _ _ _ G' P' s)) cf1 X1) as (cf1s & X1s & E1s).
    exists cfs, cf1s; repeat split; first [exact Xs | exact X1s | apply Es | apply E1s]. }
  assert (Ec : forall s s0, Semantics.sat s0 (csubst s cf) <-> Semantics.sat s0 (csubst s cf1))
    by (intros s s0; rewrite !CartesianInterval_Conj.Semantics.sat_csubst; symmetry; apply E1).
  assert (KL : forall s cfs, cidp (comp_shift s (b tau rho delta)) cfs -> NbeIdHead.cof_iff cfs (csubst s cf) ->
    cper (ty_subst tau (ty_subst1 (pair a0 u) C)) (cenv_shift s rho) (dcomp s delta)
      (ceval (idJ_under (ty_dsubst (dcomp s delta) (ty_subst tau A)) (ty_dsubst (dcomp s delta) (ty_subst (up tau) C))
              (tm_dsubst (dcomp s delta) (tm_subst tau c)) cfs)
         (ccons (cidpath (comp_shift s (b tau rho delta))) (cenv_shift s rho)) dvar)
      (comp_shift s Y')).
  { intros s cfs Xs Es.
    apply (cper_shift_idJ_under _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G' (creg_idpath _ Rb')).
    apply (cper_idJ_read_shift _ _ _ _ _ s cfs _ Hs G G' E P P' Xs).
    intros s0; rewrite (Es s0); apply Ec. }
  (* Each [idJ] reads, at each stage, its guarded instance there. *)
  assert (L : cper (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta
                (ceval (tm_subst tau (idJ A C c u)) rho delta) Y').
  { apply (cper_glue k _ _ _ _ _ G (ex_intro _ R DM) (creg_eval _ _ _ G) HYY); intros s.
    destruct (St s) as (cfs & cf1s & Xs & X1s & Es & E1s).
    eexists; split; [exact (KL s cfs Xs Es) | left].
    exact (rcof_idJ_pair _ _ _ _ _ _ _ _ G (cidp_reads _ _ _ Rb Xs)). }
  assert (L' : cper (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta
                 (ceval (tm_subst tau' (idJ A' C' c' u')) rho' delta) Y').
  { apply (cper_glue k _ _ _ _ _ G (ex_intro _ R DM) (creg_eval _ _ _ G') HYY); intros s.
    destruct (St s) as (cfs & cf1s & Xs & X1s & Es & E1s).
    pose proof (cper_idJ_read_shift _ _ _ _ _ s cfs cf1s Hs G G' E P P' Xs) as Q.
    eexists; split.
    - refine (cper_trans _ _ _ _ _ _ (cereg_shift _ _ G) (cper_sym _ _ _ _ _ (cereg_shift _ _ G) (Q _))
        (KL s cfs Xs Es)).
      intros s0; rewrite (Es s0), (E1s s0); apply Ec.
    - left; exact (rcof_idJ_pair _ _ _ _ _ _ _ _ G' (cidp_reads _ _ _ Rb' X1s)). }
  exists Y'; split; [exact L | split; [exact L' | exact HY]].
Qed.

(** Where the left scrutinee reads a pair, related [idJ]s are related. *)
Lemma cper_idJ_stage delta tau rho tau' rho' cf :
  csat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau (TId A a0 a1)) rho delta (b tau rho delta) (b' tau' rho' delta) ->
  cper (ty_subst tau' (TId A a0 a1)) rho' delta (b' tau' rho' delta) (b' tau' rho' delta) ->
  cidp (b tau rho delta) cf ->
  cper (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta
    (ceval (tm_subst tau (idJ A C c u)) rho delta) (ceval (tm_subst tau' (idJ A' C' c' u')) rho' delta).
Proof.
  intros Hs G G' E P P' X.
  destruct (cper_idJ_meet _ _ _ _ _ _ Hs G G' E P P' X) as (Y & L & L' & _).
  exact (cper_trans _ _ _ _ _ _ G L (cper_sym _ _ _ _ _ G L')).
Qed.

End Core.
