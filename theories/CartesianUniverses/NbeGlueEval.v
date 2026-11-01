(** The readings of evaluated [glue]s and [unglue]s in C4's
    completeness model (C4's Norm, part (n3d8f3), docs/plans/c4-norm.md):
    an evaluated [unglue] is cofinal with the [unglue] of its evaluated
    parts; a [glue] is cofinal with its part where its cofibration
    holds, and its [unglue] reads, at each later stage, the
    equivalence's function applied to the part where the cofibration
    holds and the base elsewhere; so an [unglue] of a [glue] relates by
    gluing at the base (NbeCperStat.v's [cper_glue]) to what those
    relate to, stage by stage.

    Source: Written here, following C3's NbeGlueEval.v
    (CartesianCircle), whose lemmas it restates; C3's file follows
    C2's and C1c's NbeSplit.v (CartesianPiSigma), whose split reads at
    each stage the branch its cofibration selects there, up to the
    fuel, and is related by gluing its branches. Departures: C3's
    abbreviation [cung] is written out; the monotonicity of evaluation
    in the fuel is C4's (Fuel.v's [vunglue_at_le]); gluing is C4's, at
    a level, by agreement ([cagree]), whose first disjunct is C3's
    cofinality; and C3's [ccof_comp_eq] is NbeAgree.v's.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision,
    CartesianUniverses.NbeSemGlueTy, CartesianUniverses.Fuel,
    CartesianUniverses.NbeBeta, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeAgree, CartesianUniverses.NbeNeUnglue,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeSubstWk, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeSemGlueTy.
From Loquat.CartesianUniverses Require Import Fuel NbeBeta NbeShiftLaws NbeAgree NbeNeUnglue NbeShiftCodes NbeCofReadings
  NbeSubstWk.
Import ListNotations.

(** * Evaluated [unglue]s *)

Lemma ceval_unglue_S a f g rho delta n :
  ceval (unglue a f g) rho delta (S n)
  = vunglue_at n a (cat rho (S n)) delta (eval n f (cat rho (S n)) delta)
      (eval n g (cat rho (S n)) delta).
Proof. reflexivity. Qed.

Lemma ccof_eval_unglue a f g rho delta : cereg rho ->
  ccof (ceval (unglue a f g) rho delta) (cunglue a rho delta (ceval f rho delta) (ceval g rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    rewrite ceval_unglue_S; unfold cunglue, ceval.
    apply vunglue_at_le; [lia | apply env_le_refl | apply seq_refl
      | intros s; apply eval_le; [lia | apply env_le_refl]
      | intros s; apply eval_le; [lia | apply env_le_refl]].
  - exists (S m); intros sigma; rewrite ceval_unglue_S; unfold cunglue, ceval.
    apply vunglue_at_le; [lia | apply cat_le; [exact G | lia] | apply seq_refl
      | intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]]
      | intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]]].
Qed.

(** * Evaluated [glue]s *)

Lemma ceval_glue_S a t u rho delta n sigma :
  ceval (glue a t u) rho delta (S n) sigma
  = if decide [] (csubst (dcomp sigma delta) a) then eval n t (cat rho (S n)) delta sigma
    else RGlue (eval n u (cat rho (S n)) delta sigma).
Proof. reflexivity. Qed.

(** Where its cofibration holds, a [glue] is cofinal with its part. *)
Lemma ccof_glue_on a t u rho delta : cereg rho -> decide [] (csubst delta a) = true ->
  ccof (ceval (glue a t u) rho delta) (ceval t rho delta).
Proof.
  intros G Ea.
  assert (E : forall n sigma, ceval (glue a t u) rho delta (S n) sigma
                = eval n t (cat rho (S n)) delta sigma)
    by (intros n sigma; rewrite ceval_glue_S, (decide_dcomp _ _ _ Ea); reflexivity).
  split; intros m; [exists m | exists (S m)]; intros sigma.
  - destruct m as [| n]; [exact I |]; rewrite E; apply eval_le; [lia | apply env_le_refl].
  - rewrite E; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** Where its cofibration holds at a later stage, a [glue] shifted
    there is cofinal with its part shifted there. *)
Lemma ccof_glue_shift_on a t u rho delta sigma : cereg rho ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  ccof (comp_shift sigma (ceval (glue a t u) rho delta)) (comp_shift sigma (ceval t rho delta)).
Proof.
  intros G E.
  eapply ccof_trans; [apply ccof_comp_eq, comp_eq_shift_eval, G |].
  eapply ccof_trans; [apply ccof_glue_on; [apply cereg_shift, G | exact E] |].
  apply ccof_comp_eq, comp_eq_sym, comp_eq_shift_eval, G.
Qed.

(** Off its cofibration at a stage, the [unglue] of a [glue] reads
    there, up to the fuel, what the base reads. *)
Lemma rcof_unglue_glue_off a a0 t u rho delta rho1 wf sigma : cereg rho ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  decide [] (csubst (dcomp sigma delta) a0) = false ->
  rcof (fun m => cunglue a rho1 delta wf (ceval (glue a0 t u) rho delta) m sigma)
    (fun m => comp_shift sigma (ceval u rho delta) m dvar).
Proof.
  intros G E E0.
  eapply rcof_trans; [apply rcof_cunglue_off; [apply creg_eval, G | exact E] |].
  eapply rcof_trans; [| apply rcof_shift_id, creg_eval, G].
  split; intros m; [exists m | exists (S m)]; cbv beta.
  - destruct m as [| n]; [exact I |]; rewrite ceval_glue_S, E0; cbn [vunglue].
    apply eval_le; [lia | apply env_le_refl].
  - rewrite ceval_glue_S, E0; cbn [vunglue].
    apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** Where its cofibration holds at a later stage, an [unglue] shifted
    there is cofinal with the equivalence's function there applied to
    its argument shifted there. *)
Lemma ccof_cung_shift_on a f rho delta c sigma : cereg rho -> creg c ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  ccof (comp_shift sigma (cunglue a rho delta (ceval f rho delta) c))
    (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) (comp_shift sigma c)).
Proof.
  intros G Rc E.
  eapply ccof_trans; [apply ccof_comp_eq, comp_eq_unglue_shift; [exact G | exact Rc] |].
  apply ccof_unglue_on; [exact E | apply creg_eval, cereg_shift, G | apply creg_shift, Rc].
Qed.

(** So the [unglue] of a [glue] there is cofinal with the function
    applied to the part. *)
Lemma ccof_unglue_glue_on a a0 f t u rho1 rho0 delta sigma : cereg rho1 -> cereg rho0 ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  decide [] (csubst (dcomp sigma delta) a0) = true ->
  ccof (comp_shift sigma (cunglue a rho1 delta (ceval f rho1 delta) (ceval (glue a0 t u) rho0 delta)))
    (capp (cfst (ceval f (cenv_shift sigma rho1) (dcomp sigma delta)))
       (comp_shift sigma (ceval t rho0 delta))).
Proof.
  intros G1 G0 E E0; pose proof (cereg_shift sigma _ G1) as G1s.
  eapply ccof_trans; [apply ccof_cung_shift_on; [exact G1 | apply creg_eval, G0 | exact E] |].
  apply ccof_app;
    [apply creg_fst, creg_eval, G1s | apply creg_fst, creg_eval, G1s
    | apply creg_shift, creg_eval, G0 | apply creg_shift, creg_eval, G0 | apply ccof_refl
    | apply ccof_glue_shift_on; [exact G0 | exact E0]].
Qed.

(** * Gluing the [unglue] of a [glue] *)

(** The [unglue] of a [glue], along cofibrations that hold at the same
    later stages, relates to a computation that, at each later stage,
    the equivalence's function applied to the part relates to where the
    cofibration holds, and the base elsewhere. *)
Lemma cper_unglue_glue l B rho delta a a0 f rho1 t u rho0 d :
  cereg rho -> cereg rho1 -> cereg rho0 -> cteq l B rho delta B rho delta -> cper B rho delta d d ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta) a0)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho1) (dcomp sigma delta)))
          (comp_shift sigma (ceval t rho0 delta)))
       (comp_shift sigma d)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = false ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (comp_shift sigma (ceval u rho0 delta)) (comp_shift sigma d)) ->
  cper B rho delta (cunglue a rho1 delta (ceval f rho1 delta) (ceval (glue a0 t u) rho0 delta)) d.
Proof.
  intros G G1 G0 BB D Ha0 Hon Hoff.
  assert (RK : creg (cunglue a rho1 delta (ceval f rho1 delta) (ceval (glue a0 t u) rho0 delta)))
    by (apply creg_unglue; apply creg_eval; assumption).
  apply (cper_glue l B rho delta _ d G BB RK D).
  intros sigma; destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:E.
  - exists (comp_shift sigma (cunglue a rho1 delta (ceval f rho1 delta) (ceval (glue a0 t u) rho0 delta))).
    split; [| left; apply rcof_shift_id, RK].
    exact (cper_l_ccof _ _ _ _ _ _ (cereg_shift sigma _ G) (creg_shift sigma _ RK)
             (ccof_sym _ _ (ccof_unglue_glue_on _ _ _ _ _ _ _ _ _ G1 G0 E
                              (eq_trans (eq_sym (Ha0 sigma)) E)))
             (Hon sigma E)).
  - exists (comp_shift sigma (ceval u rho0 delta)); split; [exact (Hoff sigma E) |].
    left; apply rcof_unglue_glue_off; [exact G0 | exact E | rewrite <- Ha0; exact E].
Qed.
