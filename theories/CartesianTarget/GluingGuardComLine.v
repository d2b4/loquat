(** The line's hypotheses of composition in C5's guarded gluing
    judgments (GluingGuardCom.v's [ggsem_com_at]) from the line's
    guarded judgments: a line equal to itself at every pair of guarded
    substitutions is valid ([kvalid]) at each guarded glued
    substitution ([ggenv_kvalid]); so a composition is glued where its
    line is glued at guarded instances, its model judgment by
    NbeSemGuardCom.v's [cgsem_com_line] and its Kan predicate by
    GluingKanAll.v's [gkan_all] ([ggsem_com_line]); and so is a
    composition along a family's instance under the binder at a
    guarded term ([ggsem_com_subst1]), as [transport] in [idJ_pair]
    has it. Part (n5d5e4c3f2) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingComRule.v
    ([genv_kvalid], [gsem_com_of_kan]), restated over guarded glued
    substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Import NbeKanValidParts NbeKanValidWf NbeSemGuardId
  GluingKanAll GluingGuardSigma.
From Loquat.CartesianTarget Require Export GluingGuardCom.

(** * The line's validity *)

(** A line equal to itself at every pair of guarded substitutions is
    valid at each guarded glued substitution. *)
Lemma ggenv_kvalid l phi Gamma PT cg kg A Delta tau rho delta :
  cgline_lvl phi Gamma PT cg kg l A A ->
  ggenv phi Gamma PT cg kg Delta tau rho delta -> kvalid l A (cenv_shift dshift rho) (dup delta).
Proof.
  intros CA ((Hs & HG & _ & G & Hp & _) & K & _).
  apply (kvalid_of_lines _ _ _ _ G); intros xi s sigma x.
  assert (GE : cereg (cenv_shift sigma (cenv_ren xi (cenv_shift s rho)))) by reg.
  assert (Hq : preach rho delta (cenv_shift sigma (cenv_ren xi (cenv_shift s rho)))
    (dscons x (dcomp sigma (dcomp s delta)))).
  { exists (cenv_shift sigma (cenv_ren xi (cenv_shift s rho))), (dcomp sigma (dcomp s delta)), x.
    exact (Logic.conj (kreach_shift _ _ _ _ _ _ _ (kreach_ren _ _ _ _ _ _ _ _ (kreach_refl _ _ _)))
      (Logic.conj GE (Logic.conj (ceenv_refl _) (seq_refl _)))). }
  destruct (pts_ctx_preach _ _ _ _ _ _ HG G Hs Hp Hq) as (_ & Hs' & Hp').
  assert (K' : cguard (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (dscons x (dcomp sigma (dcomp s delta))) var (cenv_shift sigma (cenv_ren xi (cenv_shift s rho)))).
  { pose proof (cguard_kripke _ _ _ _ _ _ _ _ xi s (csem_ctx_of _ _ HG) Hs G K) as K1.
    assert (G1 : cereg (cenv_ren xi (cenv_shift s rho))) by reg.
    pose proof (cguard_shift _ _ _ _ _ _ _ sigma G1 K1) as K2.
    intros s' Ha; pose proof (cguard_dlift _ _ _ _ _ _ _ x GE K2 s' Ha) as H.
    refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ H); intros [| n]; reflexivity. }
  pose proof (CA _ _ _ _ _ Hs' GE GE (Logic.conj Hp' (Logic.conj K' K'))) as C.
  rewrite ty_subst_id in C; exact C.
Qed.

(** At a higher level. *)
Lemma cgline_lvl_cumu phi Gamma PT cg kg l l' A A' : l <= l' ->
  cgline_lvl phi Gamma PT cg kg l A A' -> cgline_lvl phi Gamma PT cg kg l' A A'.
Proof.
  intros Hl H delta tau rho tau' rho' Hs G G' E; exact (cteq_cumu _ _ _ _ _ _ _ _ Hl (H _ _ _ _ _ Hs G G' E)).
Qed.

(** * The rule *)

(** The composition of the rule [T_com] is glued where its line is
    glued at guarded instances, its sides equal and Kan at guarded
    substitutions. *)
Theorem ggsem_com_line l phi Gamma PT cg kg A r r' a t b :
  ggtm_eq phi Gamma PT cg kg (com A r r' a t b) (com A r r' a t b) (ty_dsubst1 r' A) ->
  ggsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) A ->
  cgline_lvl phi Gamma PT cg kg l A A -> cgkan_line phi Gamma PT cg kg l A A ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) (cshift_ctx phi)) (dctx zeta (dshift_ctx Gamma))
     (ty_dsubst zeta (ty_dshift PT)) (csubst zeta (cshift cg)) (tm_dsubst zeta (tm_dshift kg))
     (ty_dsubst zeta A) (ty_dsubst zeta A)) ->
  ggsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) t A ->
  cgv_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) t t A ->
  ggsem_tm phi Gamma PT cg kg b (ty_dsubst1 r A) -> cgv_eq phi Gamma PT cg kg b b (ty_dsubst1 r A) ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  ggsem_tm phi Gamma PT cg kg (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros Hc (lA & IA) CA K HA It Vt Ib Vb Ctb.
  assert (Cc : cgsem_tm_eq phi Gamma PT cg kg (com A r r' a t b) (com A r r' a t b) (ty_dsubst1 r' A)).
  { apply (cgsem_com_line _ _ _ _ _ l); try assumption; try apply E_refl;
      [apply E_hyp; left; reflexivity | apply E_hyp; left; reflexivity
      | exact (cgv_at _ _ _ _ _ _ _ _ Vt) | exact (cgv_at _ _ _ _ _ _ _ _ Vb)]. }
  pose proof (cgline_lvl_cumu _ _ _ _ _ _ _ _ _ (Nat.le_max_l l lA) CA) as CA'.
  refine (ggsem_com_at (max l lA) _ _ _ _ _ _ _ _ _ _ _ Hc Cc _ CA' HA It Vt Ib Vb Ctb _ _).
  - intros Delta tau rho delta Hg s; destruct (IA _ _ _ _ Hg s) as (P & E & D & Hp).
    exists P, E; exact (Logic.conj (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_r l lA) D) Hp).
  - intros Delta tau rho delta Hg; exact (ggenv_kvalid _ _ _ _ _ _ _ _ _ _ _ CA' Hg).
  - intros Delta tau rho delta Hg; exact (gkan_all _ A rho delta (proj1 (proj2 (proj2 (proj2 (proj1 Hg)))))).
Qed.

(** * At a family's instance *)

(** Along a family's instance under the binder at a guarded term, the
    family judged over every related substitution and glued. *)
Theorem ggsem_com_subst1 l phi Gamma PT cg kg S D w r r' a t b :
  ggtm_eq phi Gamma PT cg kg (com (ty_subst1 w D) r r' a t b) (com (ty_subst1 w D) r r' a t b)
    (ty_dsubst1 r' (ty_subst1 w D)) ->
  wf_ty (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) S ->
  wf_ty (cshift_ctx phi) (S :: dshift_ctx (PT :: Gamma)) D ->
  gsem_ty (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) S ->
  gsem_ty (cshift_ctx phi) (S :: dshift_ctx (PT :: Gamma)) D ->
  csem_ty_lvl (cshift_ctx phi) (S :: dshift_ctx (PT :: Gamma)) l D D ->
  ckan_line (cshift_ctx phi) (S :: dshift_ctx (PT :: Gamma)) l D D ->
  cgv_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) w w S ->
  ggsem_tm (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) w S ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) (cshift_ctx phi)) (dctx zeta (dshift_ctx Gamma))
     (ty_dsubst zeta (ty_dshift PT)) (csubst zeta (cshift cg)) (tm_dsubst zeta (tm_dshift kg))
     (ty_dsubst zeta (ty_subst1 w D)) (ty_dsubst zeta (ty_subst1 w D))) ->
  ggsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    t (ty_subst1 w D) ->
  cgv_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    t t (ty_subst1 w D) ->
  ggsem_tm phi Gamma PT cg kg b (ty_dsubst1 r (ty_subst1 w D)) ->
  cgv_eq phi Gamma PT cg kg b b (ty_dsubst1 r (ty_subst1 w D)) ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r (ty_subst1 w D)) ->
  ggsem_tm phi Gamma PT cg kg (com (ty_subst1 w D) r r' a t b) (ty_dsubst1 r' (ty_subst1 w D)).
Proof.
  intros Hc WS WD IS ID CD KD Vw Iw HA It Vt Ib Vb Ctb.
  pose proof (cgv_at _ _ _ _ _ _ _ _ Vw) as Cw.
  apply (ggsem_com_line l); try assumption.
  - exact (ggsem_ty_subst1 _ _ _ _ _ _ _ _ WS WD IS ID Vw Iw).
  - exact (cgline_lvl_subst1 _ _ _ _ _ _ _ _ _ _ _ CD Cw).
  - exact (cgkan_line_subst1 _ _ _ _ _ _ _ _ _ _ _ KD Cw).
Qed.
