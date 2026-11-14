(** Sums' eliminator in C5's completeness model where both scrutinees
    read one neutral at a stage: both [sumrec]s read there the neutral
    [sumrec] of the common readbacks of the motive and of the branches
    ([sumrec_stage_ne]), the case of a neutral of [sumrec]'s
    congruence. Each side reads back its motive under the variable
    reflected at its own neutral's closure, and its branches under the
    variables reflected at that closure's parts; NbeSumVar.v relates
    each to the one reflected at the sum's own closure, so the two
    sides' are related, and the motive and branches read back alike
    ([sumrec_branch_rb]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemIfStage.v
    ([if_branch_rb], [if_stage_ne]), whose neutral is a normal form
    where [sumrec]'s is a neutral at a sum with an environment of its
    own, and whose branches bind no variable. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSemSumrecBranch NbeNeSumrec NbeSumVar NbeSemSum
  NbeSemMotive NbeCperStat NbeSumRel NbeShiftLaws NbeRegularRead Typing.

Section Sumrec.

Variables (phi : list cof) (Gamma : list ty) (A B C C' : ty) (u u' l l' r r' : tm) (lC : nat).
Hypotheses (HC : csem_ty_lvl phi (TSum A B :: Gamma) lC C C')
  (HCl : csem_ty_lvl phi (TSum A B :: Gamma) lC C C)
  (Hu : csem_tm_eq phi Gamma u u' (TSum A B))
  (Hl : csem_tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C))
  (Hr : csem_tm_eq phi (B :: Gamma) r r' (sumrec_inr_ty C)).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : csat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation M := (ty_subst (scons (tm_subst tau u) tau) C).
Local Notation b := (ceval (tm_subst tau u) rho delta).
Local Notation b' := (ceval (tm_subst tau' u') rho' delta).
Local Notation c := (ceval (sumrec (ty_subst (up tau) C) (tm_subst (up tau) l) (tm_subst (up tau) r)
                              (tm_subst tau u)) rho delta).
Local Notation c' := (ceval (sumrec (ty_subst (up tau') C') (tm_subst (up tau') l') (tm_subst (up tau') r')
                               (tm_subst tau' u')) rho' delta).

(** The variable [var 0] reflected at a closure whose environment is
    renamed past it. *)
Local Notation xv F d T := (creflect T (cenv_ren S F) d (var 0)).

(** * The branches *)

(** Variables related at a part of the sum, reflected at the parts of
    the two neutrals' closures, give branches that read back alike,
    under their injections. *)
Lemma sumrec_branch_rb (bp : bool) sigma N d1 A1 B1 N' d1' A1' B1' : cereg N -> cereg N' ->
  cper (ty_subst tau (spart bp A B)) (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta)
    (xv N d1 (spart bp A1 B1)) (xv N' d1' (spart bp A1' B1')) ->
  exists t,
    crb (ty_subst (up tau) C) (ccons (cinj bp (xv N d1 (spart bp A1 B1))) (cenv_ren S (cenv_shift sigma rho)))
      (dcomp sigma delta)
      (ceval (tm_subst (up tau) (if bp then l else r))
         (ccons (xv N d1 (spart bp A1 B1)) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta)) t /\
    crb (ty_subst (up tau') C') (ccons (cinj bp (xv N' d1' (spart bp A1' B1'))) (cenv_ren S (cenv_shift sigma rho')))
      (dcomp sigma delta)
      (ceval (tm_subst (up tau') (if bp then l' else r'))
         (ccons (xv N' d1' (spart bp A1' B1')) (cenv_ren S (cenv_shift sigma rho'))) (dcomp sigma delta)) t.
Proof.
  intros GN GN' PX.
  destruct (csem_kripke _ _ _ _ _ _ _ S sigma (proj1 (proj1 Hu)) Hs G G' E) as (Hs2 & G2 & G2' & E2).
  set (x := xv N d1 (spart bp A1 B1)) in *; set (x' := xv N' d1' (spart bp A1' B1')) in *.
  assert (Rx : creg x) by (apply creg_reflect, cereg_ren, GN).
  assert (Rx' : creg x') by (apply creg_reflect, cereg_ren, GN').
  assert (Gx : cereg (ccons x (cenv_ren S (cenv_shift sigma rho)))) by (apply cereg_ccons; assumption).
  assert (Gx' : cereg (ccons x' (cenv_ren S (cenv_shift sigma rho')))) by (apply cereg_ccons; assumption).
  assert (Gi : cereg (ccons (cinj bp x) (cenv_ren S (cenv_shift sigma rho))))
    by (apply cereg_ccons; [apply (creg_inj bp), Rx | exact G2]).
  assert (Gi' : cereg (ccons (cinj bp x') (cenv_ren S (cenv_shift sigma rho'))))
    by (apply cereg_ccons; [apply (creg_inj bp), Rx' | exact G2']).
  assert (Hv : csem_tm_eq phi (spart bp A B :: Gamma) (if bp then l else r) (if bp then l' else r')
                 (if bp then sumrec_inl_ty C else sumrec_inr_ty C)) by (destruct bp; assumption).
  pose proof (proj2 Hv _ _ _ _ _ Hs2 Gx Gx' (csub_per_up _ _ _ _ _ _ _ _ _ G2 G2' E2 PX)) as W.
  rewrite ty_subst_up_sumrec_inj in W.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs2) G2 G2' E2) as E2l.
  destruct (proj2 (proj1 Hu)) as (kS & HS); destruct (HS _ _ _ _ _ Hs2 G2 G2 E2l) as (RS & DS).
  assert (Hxx : forall y y',
    cper (ty_subst tau (spart bp A B)) (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta) y y' ->
    cper (ty_subst tau (TSum A B)) (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta) (cinj bp y) (cinj bp y'))
    by (intros y y' Hy; destruct bp; [exact (cper_sum_inl _ _ _ _ _ _ _ _ G2 DS Hy)
                                     | exact (cper_sum_inr _ _ _ _ _ _ _ _ G2 DS Hy)]).
  (* The injection of the variable is the value of [tinl (var 0)] or [tinr (var 0)]. *)
  assert (Hi : cper (ty_subst tau (TSum A B)) (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta) (cinj bp x)
                 (ceval (if bp then tinl (var 0) else tinr (var 0)) (ccons x (cenv_ren S (cenv_shift sigma rho)))
                    (dcomp sigma delta))).
  { refine (cper_r_ccof _ _ _ _ _ _ G2 (creg_eval _ _ _ Gx) _ (Hxx _ _ (cper_refl _ _ _ _ _ G2 PX))).
    apply ccof_sym;
      apply (ccof_trans _ (cinj bp (ceval (var 0) (ccons x (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta))));
      [destruct bp; [apply ccof_eval_inl | apply ccof_eval_inr]; exact Gx
      | exact (ccof_inj bp _ _ (ccof_var 0 _ _ Gx))]. }
  pose proof (csub_per_sym _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs2) _ _ _ _ Gx G2
                (csub_per_wk_l _ _ _ _ _ _ x G2 G2 Rx E2l)) as Ew.
  pose proof (HCl _ _ _ _ _ Hs2 Gi Gx (csub_per_up_l _ _ _ _ _ _ _ _ _ G2 Gx Ew Hi)) as T'.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gx Gi (cteq_sym _ _ _ _ _ _ _ Gi Gx T'))) in W.
  exact (cper_crb _ _ _ _ _ _ _ _ _ Gi Gi' (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs2 G2 G2' E2 (Hxx _ _ PX)) W).
Qed.

(** * The scrutinees at one neutral *)

(** Where both scrutinees read the neutral [e] at the stage [σ], both
    [sumrec]s read the neutral [sumrec] of the common readbacks. *)
Lemma sumrec_stage_ne sigma e m1 A1 B1 N1 d1 m1' A1' B1' N1' d1' :
  b m1 (dcomp dvar sigma) = RNe (TSum A1 B1) N1 d1 e ->
  b' m1' (dcomp dvar sigma) = RNe (TSum A1' B1') N1' d1' e ->
  exists e', nterm e' /\
    cneu lC (uels lC) M (cenv_shift sigma rho) (dcomp sigma delta) c sigma e' /\
    cneu lC (uels lC) M (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e'.
Proof.
  intros Eb Eb'.
  pose proof (proj2 Hu delta tau rho tau' rho' Hs G G' E) as Hx; cbn [ty_subst] in Hx.
  pose proof (cper_refl _ _ _ _ _ G Hx) as Hbb; pose proof (cper_refl_r _ _ _ _ _ G Hx) as Hb'b'.
  set (N := cne_env b (dcomp dvar sigma)); set (N' := cne_env b' (dcomp dvar sigma)).
  assert (GN : cereg N) by (apply cereg_cne, creg_eval, G).
  assert (GN' : cereg N') by (apply cereg_cne, creg_eval, G').
  (* The variables of the motive, at each side's neutral, related at the sum. *)
  destruct (csem_kripke _ _ _ _ _ _ _ S sigma (proj1 (proj1 Hu)) Hs G G' E) as (Hs2 & G2 & G2' & E2).
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs2) G2 G2' E2) as E2l.
  destruct (proj2 (proj1 Hu)) as (kS & HS); pose proof (HS _ _ _ _ _ Hs2 G2 G2 E2l) as TS; cbn [ty_subst] in TS.
  assert (Hv0 : nterm (var 0))
    by (split; [intros [H | [H | [H | [H | (? & H)]]]]; discriminate | intros [H | (? & H)]; discriminate]).
  pose proof (cper_sum_var _ _ _ _ _ _ sigma _ _ _ _ _ _ S (var 0) G Hbb Eb TS) as V.
  pose proof (cper_sum_var _ _ _ _ _ _ sigma _ _ _ _ _ _ S (var 0) G Hb'b' Eb' TS) as V'.
  pose proof (cper_trans _ _ _ _ _ _ G2 (cper_sym _ _ _ _ _ G2 V) V') as XX.
  assert (PA : forall bp, cper (spart bp (ty_subst tau A) (ty_subst tau B)) (cenv_ren S (cenv_shift sigma rho))
     (dcomp sigma delta) (xv N d1 (spart bp A1 B1)) (xv N' d1' (spart bp A1' B1'))).
  { intros bp.
    exact (cper_trans _ _ _ _ _ _ G2
             (cper_sym _ _ _ _ _ G2 (sum_var_part0 _ _ _ _ _ sigma _ _ _ _ _ _ S bp (var 0) G Hbb Eb Hv0))
             (sum_var_part0 _ _ _ _ _ sigma _ _ _ _ _ _ S bp (var 0) G Hb'b' Eb' Hv0)). }
  (* The common readbacks of the motive and the branches. *)
  destruct (cteq_crbty _ _ _ _ _ _ _ (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ XX)) G2)
              (cereg_ccons _ _ (proj2 (cper_reg _ _ _ _ _ XX)) G2')
              (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs2 G2 G2' E2 XX)) as (TC & HT & HT').
  destruct (sumrec_branch_rb true sigma N d1 A1 B1 N' d1' A1' B1' GN GN' (PA true)) as (tl & H1 & H1').
  destruct (sumrec_branch_rb false sigma N d1 A1 B1 N' d1' A1' B1' GN GN' (PA false)) as (tr & H2 & H2').
  (* The motive's instance at each scrutinee, at the stage. *)
  pose proof (csat_comp _ sigma _ Hs) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1. pose proof (cereg_shift sigma _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ sigma (proj1 (proj1 Hu)) Hs G G' E) as E1.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs1) G1 G1' E1) as E1l.
  pose proof (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (comp_eq_shift_eval sigma (tm_subst tau u) rho delta G)
                (cper_shift _ _ _ _ _ sigma G Hbb)) as Hxs.
  assert (Gb : cereg (ccons (comp_shift sigma b) (cenv_shift sigma rho)))
    by (apply cereg_ccons; [apply creg_shift, creg_eval, G | exact G1]).
  assert (Gb' : cereg (ccons (comp_shift sigma b') (cenv_shift sigma rho')))
    by (apply cereg_ccons; [apply creg_shift, creg_eval, G' | exact G1']).
  pose proof (cteq_sym _ _ _ _ _ _ _ Gb G1 (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l Hxs)) as Te.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ G1 Gb Gb' Te
                (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1 (cper_shift _ _ _ _ _ sigma G Hx))) as Te'.
  exists (sumrec TC tl tr e); split; [split; [intros [H | [H | [H | [H | (? & H)]]]]; discriminate
                                         | intros [H | (? & H)]; discriminate] | split].
  - refine (cneu_sumrec _ _ _ _ _ _ _ A1 B1 N d1 e TC tl tr G GN _ HT H1 H2 _ _ _ _ Te).
    exists m1; intros m Hm; exact (cne_reads _ _ _ _ _ _ _ (proj1 (creg_eval _ _ _ G)) Eb m Hm).
  - refine (cneu_sumrec _ _ _ _ _ _ _ A1' B1' N' d1' e TC tl tr G' GN' _ HT' H1' H2' _ _ _ _ Te').
    exists m1'; intros m Hm; exact (cne_reads _ _ _ _ _ _ _ (proj1 (creg_eval _ _ _ G')) Eb' m Hm).
Qed.

End Sumrec.
