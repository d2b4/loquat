(** The rule of [if] in C4's completeness model, stage by stage (C4's
    Norm, part (n3d8d5a), docs/plans/c4-norm.md): at a stage where both
    scrutinees read [true] (or [false]) from then on, the [if]s are
    related through their branches; where both read a neutral, both
    read the neutral [if] of the common readbacks of the motive and the
    branches, at the level of the motive.

    Source: Written here, following C3's NbeSemIfStage.v
    (CartesianCircle), its lemmas named above. C3's file follows C2's
    and C1c's, after Abel, Normalization by Evaluation: Dependent Types
    and Impredicativity, habilitation thesis, LMU München, §3.7 (p. 32),
    whose recursor on the natural numbers computes by its rules on a
    canonical argument and is a reflected neutral on a neutral one, and
    §4.5 (p. 47), whose candidate spaces relate reflected neutrals; here
    an elimination is related by reflection where its argument is
    neutral, and by its computation rule where the argument is
    canonical. Departures: C4's family judgment chooses its level before
    the stages (NbeSemJudg.v), and a neutral [if] is read at a closure
    equal to the motive's instance at that level, which C4's reflection
    (NbeCperStat.v's [cper_reflect]) takes at one level for every stage;
    so the motive is taken here at a named level (NbeSemMotive.v's
    [csem_ty_lvl]). C3's related substitutions at a shifted stage are
    NbeSemDsubst.v's [csem_shift].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeNeIfStuck NbeSemMotive.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeShiftLaws SubstLaws.
Import ListNotations.

(** * The cases of the rule of [if] at one stage *)

Section If.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (u u' v1 v1' v2 v2' : tm) (lC : nat).
Hypotheses (HC : csem_ty_lvl phi (TBool :: Gamma) lC C C')
  (HCl : csem_ty_lvl phi (TBool :: Gamma) lC C C)
  (Hu : csem_tm_eq phi Gamma u u' TBool)
  (Hv1 : csem_tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C))
  (Hv2 : csem_tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C)).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation A := (ty_subst (scons (tm_subst tau u) tau) C).
Local Notation b := (ceval (tm_subst tau u) rho delta).
Local Notation b' := (ceval (tm_subst tau' u') rho' delta).
Local Notation c := (ceval (tif (ty_subst (up tau) C) (tm_subst tau u) (tm_subst tau v1)
                              (tm_subst tau v2)) rho delta).
Local Notation c' := (ceval (tif (ty_subst (up tau') C') (tm_subst tau' u') (tm_subst tau' v1')
                               (tm_subst tau' v2')) rho' delta).

Lemma if_scrut : cper TBool rho delta b b'.
Proof. exact (proj2 Hu delta tau rho tau' rho' Hs G G' E). Qed.

(** The premises at the stage [σ]. *)
Lemma if_at sigma :
  Instances.sat (dcomp sigma delta) phi /\ cereg (cenv_shift sigma rho) /\
  cereg (cenv_shift sigma rho') /\
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho') /\
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau (cenv_shift sigma rho).
Proof.
  pose proof (Instances.sat_comp _ sigma _ Hs) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1. pose proof (cereg_shift sigma _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ sigma (proj1 (proj1 Hu)) Hs G G' E) as E1.
  split; [exact Hs1 | split; [exact G1 | split; [exact G1' | split; [exact E1 |]]]].
  exact (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs1) G1 G1' E1).
Qed.

(** The scrutinee at the stage [σ], related to itself, and the closure
    of the motive at it. *)
Lemma if_scrut_at sigma :
  cper TBool (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma b)
    (ceval (tm_subst tau u) (cenv_shift sigma rho) (dcomp sigma delta)) /\
  cteq lC A (cenv_shift sigma rho) (dcomp sigma delta) A (cenv_shift sigma rho) (dcomp sigma delta).
Proof.
  destruct (if_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  pose proof (cper_refl _ _ _ _ _ G if_scrut) as Hbb.
  pose proof (cper_shift _ _ _ _ _ sigma G Hbb) as H.
  pose proof (comp_eq_shift_eval sigma (tm_subst tau u) rho delta G) as Eb.
  split; [exact (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) Eb H) |].
  apply (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l).
  exact (cper_shift_eval _ _ _ _ _ _ _ _ _ sigma G G G Hbb).
Qed.

(** The motive's instance at a constant read by the scrutinee from the
    stage [σ] on is its instance at the scrutinee. *)
Lemma if_motive_const sigma t : t = ttrue \/ t = tfalse -> cnf b sigma t ->
  cteq lC (ty_subst (scons t tau) C) (cenv_shift sigma rho) (dcomp sigma delta)
    A (cenv_shift sigma rho) (dcomp sigma delta).
Proof.
  intros Ht Hc.
  destruct (if_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (if_scrut_at sigma) as (Hx & _).
  destruct (proj1 (cper_bool_iff _ _ _ _ G) if_scrut) as (_ & _ & (_ & St) & _).
  destruct (proj1 (cper_bool_iff _ _ _ _ G1) Hx) as (_ & _ & _ & (Bu & _) & _).
  pose proof (comp_eq_shift_eval sigma (tm_subst tau u) rho delta G) as Eb.
  apply (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l).
  apply (cper_sym _ _ _ _ _ G1).
  apply cper_bool_const; [exact Ht | exact G1 | apply creg_eval, G1 | exact Bu |].
  intros s; apply (cnf_ext _ _ _ _ Eb), (St sigma s t Ht Hc).
Qed.

(** Where both scrutinees read [true] (or [false]) from the stage [σ]
    on, each [if] is related to its branch, and the branches are
    related. *)
Lemma if_stage_const sigma t v v' :
  t = ttrue /\ v = v1 /\ v' = v1' \/ t = tfalse /\ v = v2 /\ v' = v2' ->
  cnf b sigma t -> cnf b' sigma t ->
  cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c').
Proof.
  intros Hsel Hc Hc'.
  assert (Ht : t = ttrue \/ t = tfalse) by tauto.
  assert (Hv : csem_tm_eq phi Gamma v v' (ty_subst1 t C))
    by (destruct Hsel as [(-> & -> & ->) | (-> & -> & ->)]; assumption).
  destruct (if_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (proj1 (cper_bool_iff _ _ _ _ G) if_scrut) as (_ & _ & Bb & Bb' & _).
  pose proof (proj2 Hv _ _ _ _ _ Hs1 G1 G1' E1) as Hd.
  rewrite ty_subst_subst1, ty_subst1_up in Hd.
  replace (tm_subst tau t) with t in Hd by (destruct Ht as [-> | ->]; reflexivity).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 G1 (if_motive_const sigma t Ht Hc))) in Hd.
  assert (Hd1 : cper A (cenv_shift sigma rho) (dcomp sigma delta)
                  (comp_shift sigma (ceval (tm_subst tau v) rho delta))
                  (comp_shift sigma (ceval (tm_subst tau' v') rho' delta))).
  { refine (cper_ext _ _ _ _ _ _ _ G1 _ _
              (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G')) Hd);
      apply comp_eq_sym, comp_eq_shift_eval; assumption. }
  assert (Hsel1 : t = ttrue /\ tm_subst tau v = tm_subst tau v1 \/
                  t = tfalse /\ tm_subst tau v = tm_subst tau v2)
    by (destruct Hsel as [(-> & -> & _) | (-> & -> & _)]; tauto).
  assert (Hsel2 : t = ttrue /\ tm_subst tau' v' = tm_subst tau' v1' \/
                  t = tfalse /\ tm_subst tau' v' = tm_subst tau' v2')
    by (destruct Hsel as [(-> & _ & ->) | (-> & _ & ->)]; tauto).
  pose proof (cper_if_shift_branch _ _ _ (ty_subst (up tau) C) _ _ _ _ _ sigma t _ G1 G Hsel1 Bb Hc
    (cper_refl _ _ _ _ _ G1 Hd1)) as L.
  pose proof (cper_if_shift_branch _ _ _ (ty_subst (up tau') C') _ _ _ _ _ sigma t _ G1 G' Hsel2
    Bb' Hc' (cper_refl_r _ _ _ _ _ G1 Hd1)) as R.
  exact (cper_trans _ _ _ _ _ _ G1 L (cper_trans _ _ _ _ _ _ G1 Hd1 (cper_sym _ _ _ _ _ G1 R))).
Qed.

(** The branch selected by a constant reads back alike on both sides,
    under the constant consed to the environments. *)
Lemma if_branch_rb sigma t v v' :
  t = ttrue /\ v = v1 /\ v' = v1' \/ t = tfalse /\ v = v2 /\ v' = v2' ->
  exists t1,
    crb (ty_subst (up tau) C) (ccons (fun _ _ => RNf t) (cenv_shift sigma rho)) (dcomp sigma delta)
      (comp_shift sigma (ceval (tm_subst tau v) rho delta)) t1 /\
    crb (ty_subst (up tau') C') (ccons (fun _ _ => RNf t) (cenv_shift sigma rho'))
      (dcomp sigma delta) (comp_shift sigma (ceval (tm_subst tau' v') rho' delta)) t1.
Proof.
  intros Hsel.
  assert (Ht : t = ttrue \/ t = tfalse) by tauto.
  assert (Hv : csem_tm_eq phi Gamma v v' (ty_subst1 t C))
    by (destruct Hsel as [(-> & -> & ->) | (-> & -> & ->)]; assumption).
  destruct (if_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  pose proof (cper_rnf t (cenv_shift sigma rho) (dcomp sigma delta) G1) as Hxx.
  destruct (cper_reg _ _ _ _ _ Hxx) as (Rx & _).
  assert (Gx : cereg (ccons (fun _ _ => RNf t) (cenv_shift sigma rho))) by (apply cereg_ccons; assumption).
  assert (Gx' : cereg (ccons (fun _ _ => RNf t) (cenv_shift sigma rho'))) by (apply cereg_ccons; assumption).
  assert (Hx : cper TBool (cenv_shift sigma rho) (dcomp sigma delta) (fun _ _ => RNf t)
                 (ceval t (cenv_shift sigma rho) (dcomp sigma delta))).
  { apply cper_bool_const; [exact Ht | exact G1 | exact Rx | intros m s; right; exists t; reflexivity |].
    intros s; exists 0; intros m _; reflexivity. }
  pose proof (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l Hx) as Tl.
  pose proof (proj2 Hv _ _ _ _ _ Hs1 G1 G1' E1) as Hd.
  rewrite ty_subst_subst1, ty_subst1_up in Hd.
  replace (tm_subst tau t) with t in Hd by (destruct Ht as [-> | ->]; reflexivity).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 Gx (cteq_sym _ _ _ _ _ _ _ Gx G1 Tl))) in Hd.
  assert (Hd1 : cper (ty_subst (up tau) C) (ccons (fun _ _ => RNf t) (cenv_shift sigma rho))
                  (dcomp sigma delta)
                  (comp_shift sigma (ceval (tm_subst tau v) rho delta))
                  (comp_shift sigma (ceval (tm_subst tau' v') rho' delta))).
  { refine (cper_ext _ _ _ _ _ _ _ Gx _ _
              (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G')) Hd);
      apply comp_eq_sym, comp_eq_shift_eval; assumption. }
  exact (cper_crb _ _ _ _ _ _ _ _ _ Gx Gx'
           (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1 Hxx) Hd1).
Qed.

(** Where both scrutinees read the neutral [e] at the stage [σ], both
    [if]s read the neutral [if] of the common readbacks. *)
Lemma if_stage_ne sigma e : ~ (e = ttrue \/ e = tfalse) -> cnf b sigma e -> cnf b' sigma e ->
  exists e', nterm e' /\
    cneu lC (uels lC) A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e' /\
    cneu lC (uels lC) A (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e'.
Proof.
  intros He Hc Hc'.
  destruct (if_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (if_scrut_at sigma) as (Hx & _).
  destruct (proj1 (cper_bool_iff _ _ _ _ G) if_scrut) as (Rb & Rb' & Bb & Bb' & _).
  destruct (csem_kripke _ _ _ _ _ _ _ S sigma (proj1 (proj1 Hu)) Hs G G' E) as (_ & G2 & G2' & E2).
  pose proof (cper_rnf (var 0) (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta) G2) as Hv0.
  destruct (cper_reg _ _ _ _ _ Hv0) as (Rv0 & _).
  destruct (cteq_crbty _ _ _ _ _ _ _ (cereg_ccons _ _ Rv0 G2) (cereg_ccons _ _ Rv0 G2')
              (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G2 G2' E2 Hv0)) as (TC & HT & HT').
  destruct (if_branch_rb sigma ttrue v1 v1' (or_introl (conj eq_refl (conj eq_refl eq_refl))))
    as (t1 & H1 & H1').
  destruct (if_branch_rb sigma tfalse v2 v2' (or_intror (conj eq_refl (conj eq_refl eq_refl))))
    as (t2 & H2 & H2').
  assert (Gb : cereg (ccons (comp_shift sigma b) (cenv_shift sigma rho)))
    by (apply cereg_ccons; [apply creg_shift, creg_eval, G | exact G1]).
  assert (Gb' : cereg (ccons (comp_shift sigma b') (cenv_shift sigma rho')))
    by (apply cereg_ccons; [apply creg_shift, creg_eval, G' | exact G1']).
  pose proof (cteq_sym _ _ _ _ _ _ _ Gb G1 (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l Hx)) as Te.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ G1 Gb Gb' Te
                (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1 (cper_shift _ _ _ _ _ sigma G if_scrut)))
    as Te'.
  exists (tif TC e t1 t2); split; [split; [intros [H | H]; discriminate | intros [H | (? & H)]; discriminate] |].
  split.
  - exact (cneu_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G He (cnf_rnf _ _ _ Rb (proj1 Bb) Hc) HT H1 H2 Te).
  - exact (cneu_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' He (cnf_rnf _ _ _ Rb' (proj1 Bb') Hc')
             HT' H1' H2' Te').
Qed.

End If.

(** * Examples *)

(** The family [bool] over [bool] is equal to itself at the level [0]. *)
Example csem_ty_lvl_bool phi Gamma : csem_ty_lvl phi (TBool :: Gamma) 0 TBool TBool.
Proof. intros delta tau rho tau' rho' _ _ _ _; exists bool_rel; apply teq_bool, releq_refl. Qed.
