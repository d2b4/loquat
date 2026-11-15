(** Guarded substitutions of C5's completeness model (NbeSemGuard.v)
    lifted under a computation: the lifted substitution at the
    environment consing a computation [w] is guarded where [w] is
    related to the guard's term at every later stage at which the
    guard's cofibration holds ([cguard_up]), and so is related, as a
    guarded substitution, to one consing a term related to [w]
    ([cgsub_up_l]). [vidJ] evaluates [idJ_pair] under the pair's path
    at the environment consing it (NbeIdJPair.v). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemMotive.v
    ([csub_per_up_l]), restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeSemMotive NbeShiftLaws SubstLaws EvalSimilar.
From Loquat.CartesianTarget Require Export NbeSemGuard.
Import ListNotations.

(** * The lifted substitution under a computation *)

Lemma cguard_up phi Gamma P a k delta tau rho w : csem_ctx phi Gamma -> csat delta phi ->
  cereg rho -> creg w -> csub_per Gamma delta tau rho tau rho ->
  (forall sigma, csat (dcomp sigma delta) [a] ->
     cper (ty_subst tau P) (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma w)
       (ceval (tm_subst tau k) (cenv_shift sigma rho) (dcomp sigma delta))) ->
  cguard Gamma P a k delta (up tau) (ccons w rho).
Proof.
  intros HG Hs G Rw E Hw sigma Ha.
  set (rho1 := cenv_shift sigma rho); set (w1 := comp_shift sigma w); set (D := dcomp sigma delta).
  assert (G1 : cereg rho1) by apply cereg_shift, G.
  assert (R1 : creg w1) by apply creg_shift, Rw.
  assert (G2 : cereg (ccons w1 rho1)) by (apply cereg_ccons; assumption).
  assert (G3 : cereg (cenv_shift sigma (ccons w rho))) by (apply cereg_shift, cereg_ccons; assumption).
  pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G E) as E1.
  assert (HC : csctx Gamma D) by exact (csem_ctx_csctx _ _ _ HG (csat_comp _ _ _ Hs)).
  assert (E2 : csub_per Gamma D tau rho1 (fun n => tm_ren S (tau n)) (ccons w1 rho1))
    by exact (csub_per_sym _ _ HC _ _ _ _ G2 G1 (csub_per_wk_l _ _ _ _ _ _ _ G1 G1 R1 E1)).
  assert (Hk : cper (ty_subst tau P) rho1 D w1
    (ceval (tm_subst (fun n => tm_ren S (tau n)) k) (ccons w1 rho1) D)).
  { rewrite <- tm_ren_subst.
    refine (cper_r_sim _ _ _ _ _ _ G1 (creg_eval _ _ _ G2) _ (Hw sigma Ha)).
    intros m; apply eval_ren_sim. }
  pose proof (csub_per_up_l _ _ _ _ _ _ _ _ _ G1 G2 E2 Hk) as H.
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ G2 G3 G2 G3 (ceenv_sym _ _ (ceenv_shift_ccons _ _ _))
    (ceenv_sym _ _ (ceenv_shift_ccons _ _ _)) (seq_refl _) H).
Qed.

(** The lifted substitution under [w] and one consing a term related to
    [w] and to the guard's term where its cofibration holds. *)
Lemma cgsub_up_l phi Gamma P a k p' delta tau rho tau' rho' w : csem_ctx phi Gamma ->
  csem_tm_eq (a :: phi) Gamma p' k P -> csat delta phi -> cereg rho -> cereg rho' -> creg w ->
  csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau P) rho delta w (ceval (tm_subst tau' p') rho' delta) ->
  (forall sigma, csat (dcomp sigma delta) [a] ->
     cper (ty_subst tau P) (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma w)
       (ceval (tm_subst tau k) (cenv_shift sigma rho) (dcomp sigma delta))) ->
  cgsub Gamma P a k delta (up tau) (ccons w rho) (scons (tm_subst tau' p') tau') rho'.
Proof.
  intros HG Hk Hs G G' Rw E Hp Hw.
  pose proof (csem_ctx_csctx _ _ _ HG Hs) as HC.
  split; [exact (csub_per_up_l _ _ _ _ _ _ _ _ _ G G' E Hp) |]; split.
  - exact (cguard_up _ _ _ _ _ _ _ _ _ HG Hs G Rw (csub_per_refl_l _ _ _ _ _ _ HC G G' E) Hw).
  - exact (cguard_scons _ _ _ _ _ _ _ _ _ HG Hk Hs G' (csub_per_refl_r _ _ _ _ _ _ HC G G' E)).
Qed.
