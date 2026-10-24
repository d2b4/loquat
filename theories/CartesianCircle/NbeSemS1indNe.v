(** The rule of [s1ind] in C3's completeness model at one stage where
    both scrutinees read a normal form that selects no branch: both
    [s1ind]s read the neutral [s1ind] of common readbacks, the branch
    at [loop] read back at a fresh dimension, under [loop] there. The
    branch at [loop] is related at the motive under [loop] by the
    motive shifted past the fresh dimension, which the fundamental
    lemma's motive of an equality of types gives at the substitution
    [dshift] (NbeFundMotive.v).

    Source: Written here, after C3's NbeSemIfStage.v, whose case of
    [if] at a neutral it restates for [s1ind], with the rule [E_s1ind]
    of C3's Typing.v, after Sterling and Angiuli, arXiv 2101.11479v2,
    Fig. 10 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianCircle.NbeSemS1indStage,
    CartesianCircle.S1indReadings, CartesianCircle.NbeSemS1, CartesianCircle.NbePlam,
    CartesianCircle.NbeKanFiber, CartesianCircle.Induction, CartesianCircle.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeSemS1indStage.
From Loquat.CartesianCircle Require Import SubstLaws Induction S1indReadings NbeSemS1 NbePlam NbeKanFiber.
Import ListNotations.

(** * [loop] at the fresh dimension *)

Lemma creg_vloop0 : creg (fun _ => vloop0).
Proof.
  split; [intros m m' _ sigma; apply rle_refl |].
  intros m s s' Q; unfold vloop0; rewrite (Q 0), rloop_s1nf.
  apply (vrel_nf (s1nf (s' 0)) dvar dvar), seq_refl.
Qed.

Lemma cper_vloop0 rho0 delta0 r rho1 : cereg rho1 -> dsubst delta0 r = dvar 0 ->
  cper TS1 rho0 delta0 (fun _ => vloop0) (ceval (tloop r) rho1 delta0).
Proof.
  intros G1 Er; apply cper_s1_nf; [exact creg_vloop0 | apply creg_eval, G1 |].
  intros sigma; exists (s1nf (dsubst sigma (dvar 0))).
  destruct (cs1_loop_at (fun _ => vloop0) (dvar 0) (fun m s => eq_refl) sigma) as (C0 & S0).
  destruct (cs1_loop_at (ceval (tloop r) rho1 delta0) (dsubst delta0 r) (fun m s => eq_refl) sigma)
    as (C1 & S1).
  rewrite Er in C1, S1; repeat split; assumption.
Qed.

Lemma cper_vloop0_refl rho0 delta0 : cper TS1 rho0 delta0 (fun _ => vloop0) (fun _ => vloop0).
Proof.
  apply cper_s1_nf; [exact creg_vloop0 | exact creg_vloop0 |].
  intros sigma; exists (s1nf (dsubst sigma (dvar 0))).
  destruct (cs1_loop_at (fun _ => vloop0) (dvar 0) (fun m s => eq_refl) sigma) as (C0 & S0).
  repeat split; assumption.
Qed.

(** A variable at the circle. *)
Lemma cper_vvar0 rho0 delta0 : cper TS1 rho0 delta0 (fun _ => vvar0) (fun _ => vvar0).
Proof.
  assert (R : creg (fun _ => vvar0))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf (var 0))]).
  apply cper_s1_nf; [exact R | exact R |]; intros sigma; exists (var 0).
  split; [exists 0; intros m _; reflexivity | split; [exists 0; intros m _; reflexivity |]].
  split; intros [H | (? & H)]; discriminate.
Qed.

(** The branch at [loop] applied at the fresh dimension is the path
    shifted to it, applied there. *)
Lemma comp_eq_cloop sigma t r0 d0 : cereg r0 ->
  comp_eq (cpapp (comp_shift dshift (ceval (plam t) (cenv_shift sigma r0) (dcomp sigma d0))) (dvar 0))
    (cloop (comp_shift sigma (ceval (plam t) r0 d0))).
Proof.
  intros Gr.
  change (cloop (comp_shift sigma (ceval (plam t) r0 d0)))
    with (cpapp (comp_shift dshift (comp_shift sigma (ceval (plam t) r0 d0))) (dvar 0)).
  apply comp_eq_papp, comp_eq_shift, comp_eq_sym, comp_eq_eval_shift, Gr.
Qed.

Lemma creg_cloop sigma t r0 d0 : cereg r0 -> creg (cloop (comp_shift sigma (ceval (plam t) r0 d0))).
Proof.
  intros Gr.
  change (cloop (comp_shift sigma (ceval (plam t) r0 d0)))
    with (cpapp (comp_shift dshift (comp_shift sigma (ceval (plam t) r0 d0))) (dvar 0)).
  apply creg_papp, creg_shift, creg_shift, creg_eval, Gr.
Qed.

Section S1ind.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (b b' l l' x x' : tm).
Hypotheses (HC : csem_ty_eq phi (TS1 :: Gamma) C C')
  (HCd : csem_wf_ty (cshift_ctx phi) (TS1 :: dshift_ctx Gamma) (ty_dshift C))
  (Hb : csem_tm_eq phi Gamma b b' (ty_subst1 tbase C))
  (Hl : csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l'
          (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (Hx : csem_tm_eq phi Gamma x x' TS1).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation A := (ty_subst (scons (tm_subst tau x) tau) C).
Local Notation X := (ceval (tm_subst tau x) rho delta).
Local Notation X' := (ceval (tm_subst tau' x') rho' delta).
Local Notation c := (ceval (s1ind (ty_subst (up tau) C) (tm_subst tau b) (tm_subst (dlift tau) l)
                              (tm_subst tau x)) rho delta).
Local Notation c' := (ceval (s1ind (ty_subst (up tau') C') (tm_subst tau' b')
                               (tm_subst (dlift tau') l') (tm_subst tau' x')) rho' delta).

Lemma s1ind_base_rb sigma :
  exists tb,
    crb (ty_subst (up tau) C) (ccons (fun _ => vbase) (cenv_shift sigma rho)) (dcomp sigma delta)
      (comp_shift sigma (ceval (tm_subst tau b) rho delta)) tb /\
    crb (ty_subst (up tau') C') (ccons (fun _ => vbase) (cenv_shift sigma rho')) (dcomp sigma delta)
      (comp_shift sigma (ceval (tm_subst tau' b') rho' delta)) tb.
Proof.
  destruct (s1ind_prem_at _ _ _ _ Hx _ _ _ _ _ Hs G G' E sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  pose proof (cper_base (cenv_shift sigma rho) (dcomp sigma delta)) as Hxx.
  destruct (cper_reg _ _ _ _ _ Hxx) as (Rx & _).
  assert (Gx : cereg (ccons (fun _ => vbase) (cenv_shift sigma rho))) by (apply cereg_ccons; assumption).
  assert (Gx' : cereg (ccons (fun _ => vbase) (cenv_shift sigma rho'))) by (apply cereg_ccons; assumption).
  assert (H0 : cper TS1 (cenv_shift sigma rho) (dcomp sigma delta) (fun _ => vbase)
                 (ceval tbase (cenv_shift sigma rho) (dcomp sigma delta))).
  { apply cper_s1_nf; [exact Rx | apply creg_eval, G1 |]; intros s; exists tbase.
    split; [exists 0; intros m _; reflexivity | split; [apply crnf_eval_base |]].
    split; intros _ s'; cbn [s1act]; [exists 0; intros m _; reflexivity |].
    exists 1; intros [| m] Hm; [inversion Hm | reflexivity]. }
  pose proof (csem_motive phi Gamma TS1 C C _ _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l H0)
    as Tl.
  pose proof (proj2 Hb _ _ _ _ _ Hs1 G1 G1' E1) as Hd.
  rewrite ty_subst_subst1, ty_subst1_up in Hd; cbn [tm_subst] in Hd.
  apply (cper_teq _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ Tl)) in Hd.
  assert (Hd1 : cper (ty_subst (up tau) C) (ccons (fun _ => vbase) (cenv_shift sigma rho))
                  (dcomp sigma delta)
                  (comp_shift sigma (ceval (tm_subst tau b) rho delta))
                  (comp_shift sigma (ceval (tm_subst tau' b') rho' delta))).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ Gx Gx (ceenv_refl _) (seq_refl _) _ _
              (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G')) Hd);
      apply comp_eq_sym, comp_eq_eval_shift; assumption. }
  exact (crb_rel _ _ _ _ _ _ _ _ Gx Gx'
           (csem_motive_up _ _ _ _ _ _ _ _ _ _ _ _ HC Hs1 G1 G1' E1 Hxx) Hd1).
Qed.

Lemma s1ind_loop_rb sigma :
  exists tl,
    crb (ty_subst (up tau) C) (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift sigma rho)))
      (dcomp dshift (dcomp sigma delta))
      (cloop (comp_shift sigma (ceval (plam (tm_subst (dlift tau) l)) rho delta))) tl /\
    crb (ty_subst (up tau') C') (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift sigma rho')))
      (dcomp dshift (dcomp sigma delta))
      (cloop (comp_shift sigma (ceval (plam (tm_subst (dlift tau') l')) rho' delta))) tl.
Proof.
  destruct (s1ind_prem_at _ _ _ _ Hx _ _ _ _ _ Hs G G' E sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  pose proof (Instances.sat_comp _ dshift _ Hs1) as Hs2.
  pose proof (cereg_shift dshift _ G1) as GL. pose proof (cereg_shift dshift _ G1') as GL'.
  pose proof (csub_per_shift _ _ _ _ _ _ dshift G1 G1' E1) as EL.
  pose proof (csub_per_shift _ _ _ _ _ _ dshift G1 G1 E1l) as ELl.
  pose proof (Instances.sat_shift _ (dvar 0) _ Hs2) as HsE.
  (* The branch at [loop] at the fresh dimension, related at its type. *)
  pose proof (proj2 Hl _ _ _ _ _ HsE GL GL' (csub_per_dlift _ _ _ _ _ _ (dvar 0) GL GL' EL)) as P.
  rewrite ty_subst_subst1, ty_subst1_up in P; cbn [tm_subst] in P.
  (* Its type is the motive under [loop] at the fresh dimension. *)
  pose proof (cper_vloop0 (cenv_shift dshift (cenv_shift sigma rho))
    (dscons (dvar 0) (dcomp dshift (dcomp sigma delta))) (dvar 0) _ GL eq_refl) as Hv.
  pose proof (csem_motive _ _ TS1 _ _ _ _ _ _ _ _ _ HCd HsE GL GL
    (csub_per_dlift _ _ _ _ _ _ (dvar 0) GL GL ELl) Hv) as Tm.
  apply (cper_teq _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ Tm)) in P.
  rewrite (ty_subst_ext _ _ _ (up_dlift tau)), ty_subst_dshift in P.
  assert (Gx : cereg (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift sigma rho))))
    by (apply cereg_ccons; [exact creg_vloop0 | exact GL]).
  assert (Gx' : cereg (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift sigma rho'))))
    by (apply cereg_ccons; [exact creg_vloop0 | exact GL']).
  apply (proj1 (cper_dshift _ _ (dcomp dshift (dcomp sigma delta)) (dvar 0) _ _ Gx)) in P.
  apply (cper_plam_line _ _ _ _ _ _ _ _ dshift (dvar 0) Gx G1 G1') in P.
  pose proof (cper_ext _ _ _ _ _ _ _ _ _ Gx Gx (ceenv_refl _) (seq_refl _)
    (comp_eq_cloop _ _ _ _ G) (comp_eq_cloop _ _ _ _ G') (creg_cloop _ _ _ _ G)
    (creg_cloop _ _ _ _ G') P) as P1.
  exact (crb_rel _ _ _ _ _ _ _ _ Gx Gx'
    (csem_motive_up _ _ _ _ _ _ _ _ _ _ _ _ HC Hs2 GL GL' EL (cper_vloop0_refl _ _)) P1).
Qed.

(** Where both scrutinees read at the stage [σ] the normal form [e],
    which selects no branch, both [s1ind]s read there the neutral
    [s1ind] of the common readbacks. *)
Lemma s1ind_stage_ne sigma e : ~ s1sel e ->
  crnf (comp_shift sigma X) e -> crnf (comp_shift sigma X') e ->
  exists e', ~ (e' = ttrue \/ e' = tfalse) /\ ~ s1canon e' /\
    cneu A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e' /\
    cneu A (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e'.
Proof.
  intros He Hc Hc'.
  destruct (s1ind_prem_at _ _ _ _ Hx _ _ _ _ _ Hs G G' E sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (s1ind_scrut_at _ _ _ _ _ _ HC Hx _ _ _ _ _ Hs G G' E sigma) as (Hy & _).
  pose proof (s1ind_scrut _ _ _ _ Hx _ _ _ _ _ Hs G G' E) as HX.
  destruct (csem_kripke _ _ _ _ _ _ _ S sigma Hs G G' E) as (_ & G2 & G2' & E2).
  pose proof (cper_vvar0 (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta)) as Hv0.
  destruct (cper_reg _ _ _ _ _ Hv0) as (Rv0 & _).
  destruct (crbty_rel _ _ _ _ _ _ (cereg_ccons _ _ Rv0 G2) (cereg_ccons _ _ Rv0 G2')
              (csem_motive_up _ _ _ _ _ _ _ _ _ _ _ _ HC Hs1 G2 G2' E2 Hv0)) as (TC & HT & HT').
  destruct (s1ind_base_rb sigma) as (tb & H1 & H1').
  destruct (s1ind_loop_rb sigma) as (tl & H2 & H2').
  pose proof (cteq_sym _ _ _ _ _ _ (csem_motive phi Gamma TS1 C C _ _ _ _ _ _ _
                (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l Hy)) as Te.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ Te (csem_motive_up _ _ _ _ _ _ _ _ _ _ _ _ HC Hs1 G1 G1' E1
                (cper_shift _ _ _ _ _ sigma G HX))) as Te'.
  exists (s1ind TC tb tl e); split; [intros [H | H]; discriminate |];
    split; [intros [H | (? & H)]; discriminate |]; split.
  - exact (cneu_s1ind _ _ _ _ _ _ _ _ _ _ _ _ _ _ G He Hc HT H1 H2 Te).
  - exact (cneu_s1ind _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' He Hc' HT' H1' H2' Te').
Qed.

End S1ind.
