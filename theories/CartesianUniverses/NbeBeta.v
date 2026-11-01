(** Applications in C4's completeness model (C4's Norm, part
    (n3d8d2a), docs/plans/c4-norm.md): an evaluated application is
    cofinal with the application of its evaluated parts, and the
    application of an evaluated λ with its body evaluated under the
    environment extended by the argument.

    Source: Written here, following C3's NbeBeta.v (CartesianCircle),
    unchanged but for its imports, C4's lemmas of monotonicity in the
    fuel ([vapp_le] and [eval_le] of Fuel.v, in place of projections of
    [fuel_mono]) and [cereg_mono] in place of C3's [cat_le] and
    [cenv_mono_reg]. C3's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §4.4 (p. 46), through C2's and C1c's.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeCofReadings, CartesianUniverses.EvalStage,
    CartesianUniverses.Fuel, CartesianUniverses.FuelOrder,
    CartesianUniverses.StageLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbeCofReadings.
From Loquat.CartesianUniverses Require Import EvalStage Fuel FuelOrder StageLaws.

(** * Evaluated applications *)

(** The environment read at a fuel is below itself read at a larger
    one. *)
Lemma cat_le rho m m' : cereg rho -> m <= m' -> env_le (cat rho m) (cat rho m').
Proof. intros G Hl k; exact (cereg_mono _ G k m m' Hl). Qed.

Lemma ccof_eval_app t u rho delta : cereg rho ->
  ccof (ceval (app t u) rho delta) (capp (ceval t rho delta) (ceval u rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply vapp_le; [lia | apply eval_le; [lia | apply env_le_refl] |].
    intros s; apply eval_le; [lia | apply env_le_refl].
  - exists (S m); intros sigma.
    apply vapp_le; [lia | apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** * Applications of an evaluated λ *)

(** The environment of a closure built at the stage [σ], extended by
    an argument read at [σ], against the extended environment read at
    [σ]. *)
Lemma env_le_venv_cons sigma a rho m m' : creg a -> cereg rho -> m <= m' ->
  env_le (venv sigma (econs (a m) (cat rho m)))
    (econs (vshift sigma (a m')) (venv sigma (cat rho m'))) /\
  env_le (econs (vshift sigma (a m)) (venv sigma (cat rho m)))
    (venv sigma (econs (a m') (cat rho m'))).
Proof.
  intros Ra G Hl; split; intros [| k] s;
    first [exact (proj1 Ra m m' Hl (dcomp s sigma)) | exact (cat_le rho m m' G Hl k (dcomp s sigma))].
Qed.

Lemma ccof_app_lam t rho delta a : cereg rho -> creg a ->
  ccof (capp (ceval (lam t) rho delta) a) (ceval t (ccons a rho) delta).
Proof.
  intros G Ra.
  assert (C : forall m, env_le (cat (ccons a rho) m) (econs (a m) (cat rho m)) /\
                        env_le (econs (a m) (cat rho m)) (cat (ccons a rho) m))
    by (intros m; split; intros [| k] s; apply rle_refl).
  assert (R : forall n, erel (econs (a n) (cat rho n)) (econs (a n) (cat rho n)))
    by (intros n; apply erel_econs; [apply Ra | intros k; exact (proj2 (G k) n)]).
  split; intros m; exists (S (S m)); intros sigma.
  - eapply rle_trans;
      [exact (cmono_app _ _ (cmono_eval _ _ _ (cereg_mono _ G)) (proj1 Ra) m (S (S m))
                ltac:(lia) sigma) |].
    change (rle (eval (S m) t (econs (vshift sigma (a (S (S m)))) (venv sigma (cat rho (S (S m)))))
                  (dcomp sigma delta) dvar)
              (ceval t (ccons a rho) delta (S (S m)) sigma)).
    eapply rle_trans;
      [apply eval_le; [apply le_n | exact (proj2 (env_le_venv_cons sigma a rho _ _ Ra G (le_n _)))] |].
    eapply rle_trans; [exact (proj2 (rrel_req _ _ (eval_stage _ t _ delta sigma (R _)))) |].
    apply eval_le; [lia | apply C].
  - eapply rle_trans; [apply eval_le; [apply le_n | apply C] |].
    eapply rle_trans; [exact (proj1 (rrel_req _ _ (eval_stage _ t _ delta sigma (R _)))) |].
    change (rle (eval m t (venv sigma (econs (a m) (cat rho m))) (dcomp sigma delta) dvar)
              (eval (S m) t (econs (vshift sigma (a (S (S m)))) (venv sigma (cat rho (S (S m)))))
                 (dcomp sigma delta) dvar)).
    apply eval_le; [lia | exact (proj1 (env_le_venv_cons sigma a rho m (S (S m)) Ra G ltac:(lia)))].
Qed.

(** So an evaluated β-redex is cofinal with its body evaluated under
    the environment extended by the evaluated argument. *)
Corollary ccof_eval_beta t u rho delta : cereg rho ->
  ccof (ceval (app (lam t) u) rho delta) (ceval t (ccons (ceval u rho delta) rho) delta).
Proof.
  intros G; eapply ccof_trans; [apply ccof_eval_app, G |].
  apply ccof_app_lam; [exact G | apply creg_eval, G].
Qed.

(** * Examples *)

(** The identity applied to [true] is cofinal with [true]. *)
Example ccof_app_lam_id rho delta : cereg rho ->
  ccof (capp (ceval (lam (var 0)) rho delta) (fun _ => vtrue)) (fun _ => vtrue).
Proof.
  intros G.
  assert (Rt : creg (fun _ : nat => vtrue))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf ttrue)]).
  pose proof (ccof_app_lam (var 0) rho delta _ G Rt) as (H1 & H2).
  assert (H3 : ccof (ceval (var 0) (ccons (fun _ => vtrue) rho) delta) (fun _ => vtrue)).
  { split; intros m; [exists m | exists (S m)]; destruct m as [| m]; intros s;
    first [exact I | apply rle_refl]. }
  exact (ccof_trans _ _ _ (conj H1 H2) H3).
Qed.
