(** Applications in C3's completeness model: an evaluated application
    is cofinal with the application of its evaluated parts, and the
    application of an evaluated λ with its body evaluated under the
    environment extended by the argument.

    Source: Written here, following C2's NbeBeta.v (CartesianGlue),
    unchanged, and through it C1c's NbeBeta.v (CartesianPiSigma),
    unchanged but for its imports and the projections of [fuel_mono],
    one deeper since C2's has the law of [unglue] as its second
    conjunct.
    C1c's file follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46), where evaluation of an application applies
    the values of its parts and a closure applied to a value evaluates
    its body under the extended environment. Here evaluation takes a
    fuel, so the equations hold up to the cofinal order of NbeCofinal.v;
    and a closure built at a stage evaluates its body at the identity
    stage, which reads as the body evaluated at that stage
    (EvalStage.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeNeIf, CartesianCircle.EvalStage,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeNeIf.
From Loquat.CartesianCircle Require Import EvalStage.

(** * Evaluated applications *)

Lemma ccof_eval_app t u rho delta : cereg rho ->
  ccof (ceval (app t u) rho delta) (capp (ceval t rho delta) (ceval u rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply (proj1 (proj2 (proj2 (fuel_mono k (S k) (Nat.le_succ_diag_r k)))));
      [apply eval_le; [lia | apply env_le_refl] | intros s; apply eval_le; [lia | apply env_le_refl]].
  - exists (S m); intros sigma.
    apply (proj1 (proj2 (proj2 (fuel_mono m m (le_n m)))));
      [apply eval_le; [lia | apply cat_le; [exact G | lia]]
      | intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]]].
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
      [exact (cmono_app _ _ (cmono_eval _ _ _ (cenv_mono_reg _ G)) (proj1 Ra) m (S (S m))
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
