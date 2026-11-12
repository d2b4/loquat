(** The rule of [if] in C3's completeness model, stage by stage: at a
    stage where both scrutinees read [true] (or [false]) from then on,
    the [if]s are related through their branches; where both read a
    neutral, both read the neutral [if] of the common readbacks of the
    motive and the branches.

    Source: Written here, following C2's NbeSemIfStage.v
    (CartesianGlue), with a neutral scrutinee reading neither [base]
    nor [loop], as reflection asks (NbeGlue.v), and through it C1c's NbeSemIfStage.v
    (CartesianPiSigma), unchanged but for its imports.
    C1c's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §3.7 (p. 32), whose recursor on the natural
    numbers computes by its rules on a canonical argument and is a
    reflected neutral on a neutral one, and §4.5 (p. 47), whose
    candidate spaces relate reflected neutrals; here an elimination is
    related by reflection where its argument is neutral, and by its
    computation rule where the argument is canonical. Departure: a
    scrutinee related at [bool] may read a neutral at one stage and a
    constant at a later one, so the cases are taken stage by stage, and
    where it reads a constant [if] is related to its branch by gluing
    (NbeNeIf.v).

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeSemMotive.
From Loquat.CartesianCircle Require Import SubstLaws.
Import ListNotations.

(** * The cases of the rule of [if] at one stage *)

Section If.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (u u' v1 v1' v2 v2' : tm).
Hypotheses (HC : csem_ty_eq phi (TBool :: Gamma) C C')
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
  pose proof (csub_per_shift _ _ _ _ _ _ sigma G G' E) as E1.
  split; [exact Hs1 | split; [exact G1 | split; [exact G1' | split; [exact E1 |]]]].
  exact (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 Hu) _ Hs1) G1 G1' E1).
Qed.

(** The scrutinee at the stage [σ], related to itself, and the closure
    of the motive at it. *)
Lemma if_scrut_at sigma :
  cper TBool (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma b)
    (ceval (tm_subst tau u) (cenv_shift sigma rho) (dcomp sigma delta)) /\
  cteq A (cenv_shift sigma rho) (dcomp sigma delta) A (cenv_shift sigma rho) (dcomp sigma delta).
Proof.
  destruct (if_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  pose proof (cper_refl TBool rho delta TBool rho delta _ _ I if_scrut) as Hbb.
  pose proof (cper_shift _ _ _ _ _ sigma G Hbb) as H.
  pose proof (comp_eq_eval_shift (tm_subst tau u) rho delta sigma G) as Eb.
  assert (Hx : cper TBool (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma b)
                 (ceval (tm_subst tau u) (cenv_shift sigma rho) (dcomp sigma delta)))
    by exact (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) Eb H).
  split; [exact Hx |].
  apply (csem_motive_scons phi Gamma TBool C C _ _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _) Eb Eb
           (creg_eval _ _ _ G1) (creg_eval _ _ _ G1) H).
Qed.

(** The motive's instance at a constant read by the scrutinee from the
    stage [σ] on is its instance at the scrutinee. *)
Lemma if_motive_const sigma t : t = ttrue \/ t = tfalse -> cnf b sigma t ->
  cteq (ty_subst (scons t tau) C) (cenv_shift sigma rho) (dcomp sigma delta)
    A (cenv_shift sigma rho) (dcomp sigma delta).
Proof.
  intros Ht Hc.
  destruct (if_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (if_scrut_at sigma) as (Hx & _).
  destruct if_scrut as (Rb & _ & (_ & St) & _).
  pose proof (comp_eq_eval_shift (tm_subst tau u) rho delta sigma G) as Eb.
  apply (csem_motive_scons phi Gamma TBool C C _ _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l).
  apply (cper_sym TBool _ _ TBool (cenv_shift sigma rho) (dcomp sigma delta) _ _ I).
  apply cper_bool_const; [exact Ht | exact G1 | apply creg_eval, G1 | |].
  - exact (proj1 (proj1 (proj2 (proj2 (cper_refl TBool _ _ TBool (cenv_shift sigma rho)
             (dcomp sigma delta) _ _ I (cper_sym TBool _ _ TBool (cenv_shift sigma rho)
             (dcomp sigma delta) _ _ I Hx)))))).
  - intros s; apply (cnf_comp_eq _ _ _ _ Eb), (St sigma s t Ht Hc).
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
  destruct (if_scrut_at sigma) as (_ & TA).
  destruct if_scrut as (_ & _ & Bb & Bb' & _).
  pose proof (proj2 Hv _ _ _ _ _ Hs1 G1 G1' E1) as Hd.
  rewrite ty_subst_subst1, ty_subst1_up in Hd.
  replace (tm_subst tau t) with t in Hd by (destruct Ht as [-> | ->]; reflexivity).
  apply (cper_teq _ _ _ _ _ _ _ _ (if_motive_const sigma t Ht Hc)) in Hd.
  assert (Hd1 : cper A (cenv_shift sigma rho) (dcomp sigma delta)
                  (comp_shift sigma (ceval (tm_subst tau v) rho delta))
                  (comp_shift sigma (ceval (tm_subst tau' v') rho' delta))).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _) _ _
              (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G')) Hd);
      apply comp_eq_sym, comp_eq_eval_shift; assumption. }
  assert (Hsel1 : t = ttrue /\ tm_subst tau v = tm_subst tau v1 \/
                  t = tfalse /\ tm_subst tau v = tm_subst tau v2)
    by (destruct Hsel as [(-> & -> & _) | (-> & -> & _)]; tauto).
  assert (Hsel2 : t = ttrue /\ tm_subst tau' v' = tm_subst tau' v1' \/
                  t = tfalse /\ tm_subst tau' v' = tm_subst tau' v2')
    by (destruct Hsel as [(-> & _ & ->) | (-> & _ & ->)]; tauto).
  pose proof (cper_if_shift_branch _ _ _ (ty_subst (up tau) C) _ _ _ _ _ sigma t _ G1 TA G Hsel1 Bb Hc
    (cper_refl _ _ _ _ _ _ _ _ TA Hd1)) as L.
  pose proof (cper_if_shift_branch _ _ _ (ty_subst (up tau') C') _ _ _ _ _ sigma t _ G1 TA G' Hsel2
    Bb' Hc' (cper_refl _ _ _ _ _ _ _ _ TA (cper_sym _ _ _ _ _ _ _ _ TA Hd1))) as R.
  exact (cper_trans _ _ _ _ _ _ _ _ _ TA L
           (cper_trans _ _ _ _ _ _ _ _ _ TA Hd1 (cper_sym _ _ _ _ _ _ _ _ TA R))).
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
  pose proof (cper_rnf t (cenv_shift sigma rho) (dcomp sigma delta)) as Hxx.
  destruct (cper_reg _ _ _ _ _ Hxx) as (Rx & _).
  assert (Gx : cereg (ccons (fun _ _ => RNf t) (cenv_shift sigma rho))) by cregs.
  assert (Gx' : cereg (ccons (fun _ _ => RNf t) (cenv_shift sigma rho'))) by cregs.
  assert (Hx : cper TBool (cenv_shift sigma rho) (dcomp sigma delta) (fun _ _ => RNf t)
                 (ceval t (cenv_shift sigma rho) (dcomp sigma delta))).
  { apply cper_bool_const; [exact Ht | exact G1 | exact Rx | apply (proj1 (proj1 (proj2 (proj2 Hxx)))) |].
    intros s; exists 0; reflexivity. }
  pose proof (csem_motive phi Gamma TBool C C _ _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l Hx)
    as Tl.
  pose proof (proj2 Hv _ _ _ _ _ Hs1 G1 G1' E1) as Hd.
  rewrite ty_subst_subst1, ty_subst1_up in Hd.
  replace (tm_subst tau t) with t in Hd by (destruct Ht as [-> | ->]; reflexivity).
  apply (cper_teq _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ Tl)) in Hd.
  assert (Hd1 : cper (ty_subst (up tau) C) (ccons (fun _ _ => RNf t) (cenv_shift sigma rho))
                  (dcomp sigma delta)
                  (comp_shift sigma (ceval (tm_subst tau v) rho delta))
                  (comp_shift sigma (ceval (tm_subst tau' v') rho' delta))).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ Gx Gx (ceenv_refl _) (seq_refl _) _ _
              (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G')) Hd);
      apply comp_eq_sym, comp_eq_eval_shift; assumption. }
  exact (crb_rel _ _ _ _ _ _ _ _ Gx Gx'
           (csem_motive_up _ _ _ _ _ _ _ _ _ _ _ _ HC Hs1 G1 G1' E1 Hxx) Hd1).
Qed.

(** Where both scrutinees read the neutral [e] at the stage [σ], both
    [if]s read the neutral [if] of the common readbacks. *)
Lemma if_stage_ne sigma e : ~ (e = ttrue \/ e = tfalse) -> cnf b sigma e -> cnf b' sigma e ->
  exists e', ~ (e' = ttrue \/ e' = tfalse) /\ ~ s1canon e' /\
    cneu A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e' /\
    cneu A (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e'.
Proof.
  intros He Hc Hc'.
  destruct (if_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (if_scrut_at sigma) as (Hx & _).
  destruct if_scrut as (Rb & Rb' & Bb & Bb' & _).
  destruct (csem_kripke _ _ _ _ _ _ _ S sigma Hs G G' E) as (_ & G2 & G2' & E2).
  pose proof (cper_rnf (var 0) (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta)) as Hv0.
  destruct (cper_reg _ _ _ _ _ Hv0) as (Rv0 & _).
  destruct (crbty_rel _ _ _ _ _ _ (cereg_ccons _ _ Rv0 G2) (cereg_ccons _ _ Rv0 G2')
              (csem_motive_up _ _ _ _ _ _ _ _ _ _ _ _ HC Hs1 G2 G2' E2 Hv0)) as (TC & HT & HT').
  destruct (if_branch_rb sigma ttrue v1 v1' (or_introl (conj eq_refl (conj eq_refl eq_refl))))
    as (t1 & H1 & H1').
  destruct (if_branch_rb sigma tfalse v2 v2' (or_intror (conj eq_refl (conj eq_refl eq_refl))))
    as (t2 & H2 & H2').
  pose proof (cteq_sym _ _ _ _ _ _ (csem_motive phi Gamma TBool C C _ _ _ _ _ _ _
                (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l Hx)) as Te.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ Te (csem_motive_up _ _ _ _ _ _ _ _ _ _ _ _ HC Hs1 G1 G1' E1
                (cper_shift _ _ _ _ _ sigma G if_scrut))) as Te'.
  exists (tif TC e t1 t2); split; [intros [H | H]; discriminate |];
    split; [intros [H | (? & H)]; discriminate |]; split.
  - exact (cneu_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ G He (cnf_rnf _ _ _ Rb (proj1 Bb) Hc) HT H1 H2 Te).
  - exact (cneu_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' He (cnf_rnf _ _ _ Rb' (proj1 Bb') Hc')
             HT' H1' H2' Te').
Qed.

End If.
