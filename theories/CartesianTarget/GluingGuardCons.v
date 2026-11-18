(** The guarded glued substitutions of C5 (GluingGuard.v) that cons a
    value glued at [P], related to [k] in the model at each later stage
    where [a] holds and equal to it under [a]'s instance ([ggenv_cons]),
    and, as an instance, the evaluation of a term judged equal to [k]
    under [a] ([ggenv_scons]). [idJ] at a pair is glued at the
    substitution consing the pair's path (decisions.md, 2026-11-18).
    Part (n5d5e4c2) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingEnvExtend.v
    ([genv_cons]) for the substitution and NbeSemGuard.v
    ([cguard_scons]) for the guard.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingGuard.
From Loquat.CartesianTarget Require Import GluingIdPairRule.
Import ListNotations.

(** * Consing a term equal to [k] where [a] holds *)

Lemma cguard_cons phi Gamma P a k delta rho x : csem_ctx phi Gamma -> csat delta phi -> cereg rho ->
  creg x -> csub_per Gamma delta var rho var rho ->
  (forall s, csat (dcomp s delta) [a] ->
     cper P (cenv_shift s rho) (dcomp s delta) (comp_shift s x) (ceval k (cenv_shift s rho) (dcomp s delta))) ->
  cguard Gamma P a k delta var (ccons x rho).
Proof.
  intros HG Hs G Rx Hp Hk s Ha.
  pose proof (Hk s Ha) as H; destruct (cper_reg _ _ _ _ _ H) as (Ry & _).
  assert (GR : cereg (cenv_shift s rho)) by (apply cereg_shift, G).
  assert (G1 : cereg (ccons (comp_shift s x) (cenv_shift s rho))) by (apply cereg_ccons; assumption).
  assert (Gx : cereg (cenv_shift s (ccons x rho))) by (apply cereg_shift, cereg_ccons; assumption).
  assert (E : ceenv (ccons (comp_shift s x) (cenv_shift s rho)) (cenv_shift s (ccons x rho)))
    by (intros [| n]; apply comp_eq_refl).
  refine (csub_per_ext _ _ _ _ _ _ _ _ _ G1 Gx G1 Gx E E (seq_refl _) _); split.
  - exact (csub_per_wk _ _ _ _ _ _ _ _ GR GR Ry Ry (csem_shift _ _ _ _ _ _ _ s HG Hs G G Hp)).
  - change (stl var) with (fun n => var (S n)); cbn [scons]; rewrite ty_subst_var_ren, tm_subst_var_ren.
    apply cper_ty_ren; [exact G1 |].
    refine (cper_l_ccof _ _ _ _ _ _ GR (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_var 0 _ _ G1)) _).
    exact (cper_r_sim _ _ _ _ _ _ GR (creg_eval _ _ _ G1) (csim_ren_cons _ _ _ _) H).
Qed.

(** A glued substitution consing a value glued at [P], related to [k]
    at each later stage where [a] holds and equal to it under [a]'s
    instance, is guarded. *)
Theorem ggenv_cons phi Gamma P a k Delta tau rho delta b x l : genv phi Gamma Delta tau rho delta ->
  wf_ty phi Gamma P -> cper P rho delta x x -> gtie Delta (ty_subst tau (ty_dsubst delta P)) b x ->
  gl l P rho delta Delta (ty_subst tau (ty_dsubst delta P)) b x ->
  (forall s, csat (dcomp s delta) [a] ->
     cper P (cenv_shift s rho) (dcomp s delta) (comp_shift s x) (ceval k (cenv_shift s rho) (dcomp s delta))) ->
  tm_eq [csubst delta a] Delta b (tm_subst tau (tm_dsubst delta k)) (ty_subst tau (ty_dsubst delta P)) ->
  ggenv phi Gamma P a k Delta (scons b tau) (ccons x rho) delta.
Proof.
  intros Hg HP Hx Hy Hb Hk Hh; pose proof Hg as (Hs & HG & _ & Gr & Hp & _).
  split; [exact (genv_cons _ _ _ _ _ _ _ _ _ _ Hg HP Hx Hy Hb) |].
  split; [exact (cguard_cons _ _ _ _ _ _ _ _ (csem_ctx_of _ _ HG) Hs Gr (proj1 (cper_reg _ _ _ _ _ Hx)) Hp Hk) |].
  unfold ghead; rewrite tm_dsubst_ren, ty_dsubst_ren, tm_subst_ren, ty_subst_ren; exact Hh.
Qed.

(** The instance of a term judged equal to [k] under [a]. *)
Corollary ggenv_scons phi Gamma P a k Delta tau rho delta p : genv phi Gamma Delta tau rho delta ->
  wf_ty phi Gamma P -> has_ty phi Gamma p P -> gsem_ty phi Gamma P -> gsem_tm phi Gamma p P ->
  tm_eq (a :: phi) Gamma p k P ->
  ggenv phi Gamma P a k Delta (scons (tm_subst tau (tm_dsubst delta p)) tau) (ccons (ceval p rho delta) rho) delta.
Proof.
  intros Hg HP Tp IP Ip Hpk; pose proof Hg as (Hs & HG & _ & Gr & Hp & _).
  destruct (gsem_tm_inst _ _ _ _ IP Ip _ _ _ _ Hg) as (l & Hb).
  refine (ggenv_cons _ _ _ _ _ _ _ _ _ _ _ l Hg HP (genv_tm_cper _ _ _ _ _ _ _ _ Tp Hg)
    (genv_tm_tie _ _ _ _ _ _ _ _ Tp Hg) Hb _ (genv_tm_eq_cof _ _ _ _ _ _ _ _ _ _ Hg Hpk)).
  intros s Ha.
  assert (GR : cereg (cenv_shift s rho)) by (apply cereg_shift, Gr).
  assert (Hs1 : csat (dcomp s delta) (a :: phi)).
  { apply csat_cons; [exact (csat_comp _ _ _ Hs) | apply Ha; left; reflexivity]. }
  pose proof (proj2 (csem_tm_eq_of _ _ _ _ _ Hpk) _ _ _ _ _ Hs1 GR GR
    (csem_shift _ _ _ _ _ _ _ s (csem_ctx_of _ _ HG) Hs Gr Gr Hp)) as H.
  rewrite ty_subst_id, !tm_subst_id in H.
  exact (cper_l_eq _ _ _ _ _ _ GR (creg_shift _ _ (creg_eval _ _ _ Gr))
    (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ Gr)) H).
Qed.

(** * Examples *)

(** Under any regular environment, the substitution consing [true] to
    the empty one is a glued substitution at [bool] guarded by [true]
    where [⊤] holds. *)
Example ggenv_true rho : cereg rho ->
  ggenv [] [] TBool ctop ttrue [] (scons ttrue var) (ccons (ceval ttrue rho dvar) rho) dvar.
Proof.
  intros Gr; assert (Ht : has_ty [] [] ttrue TBool) by apply T_true, C_nil.
  exact (ggenv_scons [] [] TBool ctop ttrue [] var rho dvar ttrue (genv_nil _ Gr) (W_bool _ _ (C_nil _)) Ht
    (gsem_W_bool _ _) (gsem_T_true _ _) (Typing.E_refl _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Ht))).
Qed.
