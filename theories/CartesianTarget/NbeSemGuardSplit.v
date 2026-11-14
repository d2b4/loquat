(** Splits in the guarded judgments of C5's completeness model
    (NbeSemGuard.v): a split of two branches that agree where both
    cofibrations hold, under hypotheses entailing one of them. A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSplit.v, restated over
    guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeSplit NbeShiftLaws.
From Loquat.CartesianTarget Require Export NbeSemGuardEquiv.
Import ListNotations.

(** * The split's typing *)

Lemma cgsem_split_side phi Gamma PT cg k A a t b u delta tau rho :
  cgsem_tm_eq (b :: phi) Gamma PT cg k u u A -> cgsem_tm_eq (b :: a :: phi) Gamma PT cg k t u A ->
  csat delta (b :: phi) -> cereg rho -> cgsub Gamma PT cg k delta tau rho tau rho ->
  cper (ty_subst tau A) rho delta
    (ceval (tsplit a (tm_subst tau t) b (tm_subst tau u)) rho delta) (ceval (tm_subst tau u) rho delta).
Proof.
  intros Hu Htu Hs G E; pose proof (csat_tl _ _ _ Hs) as Hs0.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G E) as P.
  apply cper_split; [exact G | exact G | exact P | |].
  - intros sigma Ha.
    assert (Hs1 : csat (dcomp sigma delta) (b :: a :: phi)).
    { intros c [<- | [<- | Hc]];
        [exact (csat_comp _ sigma _ Hs b (or_introl eq_refl)) | exact (entails_nil_sat _ _ Ha)
                                 | exact (csat_comp _ sigma _ Hs0 c Hc)]. }
    assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
    pose proof (proj2 Htu _ _ _ _ _ Hs1 Gs Gs
                  (cgsub_shift _ _ _ _ _ _ _ _ _ _ sigma (proj1 (proj1 Hu)) Hs G G E)) as Q.
    exact (cper_ext _ _ _ _ _ _ _ Gs
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))
      (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G)) Q).
  - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G P).
Qed.

Theorem cgsem_split phi Gamma PT cg k A a t b u :
  entails phi (cor a b) -> cgsem_ty_eq phi Gamma PT cg k A A ->
  cgsem_tm_eq (a :: phi) Gamma PT cg k t t A -> cgsem_tm_eq (b :: phi) Gamma PT cg k u u A ->
  cgsem_tm_eq (b :: a :: phi) Gamma PT cg k t u A ->
  cgsem_tm_eq phi Gamma PT cg k (tsplit a t b u) (tsplit a t b u) A.
Proof.
  intros Hab HA Ht Hu Htu; split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  cbn [tm_subst].
  destruct (csat_split_stage _ _ _ _ Hs Hab) as [[Ea Hs1] | [_ Hs1]].
  - pose proof (decide_sound _ _ Ea) as Ha.
    exact (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (ccof_sym _ _ (ccof_split_l _ _ b (tm_subst tau u) _ _ G Ha))
      (ccof_sym _ _ (ccof_split_l _ _ b (tm_subst tau' u) _ _ G' Ha))
      (proj2 Ht _ _ _ _ _ Hs1 G G' E)).
  - pose proof (cgsem_split_side _ _ _ _ _ _ _ _ _ _ _ _ _ Hu Htu Hs1 G
      (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ (proj1 HA) Hs G G' E)) as L.
    pose proof (cgsem_split_side _ _ _ _ _ _ _ _ _ _ _ _ _ Hu Htu Hs1 G'
      (cgsub_refl_r _ _ _ _ _ _ _ _ _ _ (proj1 HA) Hs G G' E)) as R.
    destruct (cgsem_wf_lr _ _ _ _ _ _ _ _ _ _ _ HA Hs G G' E) as (l & T).
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G' G T)) in R.
    exact (cper_trans _ _ _ _ _ _ G L (cper_trans _ _ _ _ _ _ G
      (proj2 Hu _ _ _ _ _ Hs1 G G' E) (cper_sym _ _ _ _ _ G R))).
Qed.
