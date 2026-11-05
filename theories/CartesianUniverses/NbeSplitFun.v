(** The function of an equivalence given as a split, in C4's
    completeness model (C4's Norm, part (n3d8g7c4b2),
    docs/plans/c4-norm.md): at each stage the function of an evaluated
    split, applied, reads what the function of the branch selected
    there reads ([rcof_app_fst_split]), so it is glued to a computation
    that each branch's is related to ([cper_app_fst_split]); and the
    functions of a pair whose first component is an abstraction and of
    the identity equivalence, applied, and under a shift.

    Source: Written here, following NbeSplit.v's [rcof_split_branch]
    and [cper_split], with the application of a split's first
    projection in place of the split.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianUniverses.NbeBeta,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.NbeSemSigmaRel,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.IdentityEquiv,
    CartesianUniverses.NbeSplit, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbeBeta NbeCofReadings NbeSemSigmaRel NbeRegular NbeNeApp
  NbeShiftLaws NbeCperStat NbeSubstWk IdentityEquiv.
From Loquat.CartesianUniverses Require Export NbeSplit.
Import ListNotations.

(** * The function of a split *)

(** At a stage, the function of a split, applied, reads up to the fuel
    what the function of the branch its first cofibration selects there
    reads. *)
Lemma rcof_app_fst_split a u bc v rho delta x sigma : cereg rho -> creg x ->
  rcof (fun m => capp (cfst (ceval (tsplit a u bc v) rho delta)) x m sigma)
    (fun m => comp_shift sigma
       (capp (cfst (ceval (if decide [] (csubst (dcomp sigma delta) a) then u else v) rho delta)) x) m dvar).
Proof.
  intros G Rx; set (w := if decide [] (csubst (dcomp sigma delta) a) then u else v).
  refine (rcof_trans _ _ _ _ (rcof_shift_id _ sigma (creg_app _ _ (creg_fst _ (creg_eval w rho delta G)) Rx))).
  pose proof (ceval_split_branch a u bc v w rho delta sigma eq_refl) as E.
  destruct Rx as (Mx & _); unfold capp, cfst; split; intros m.
  - exists m; destruct m as [| n]; [exact I |]; rewrite E.
    apply vapp_le; [lia | apply vfst_le; [lia | apply eval_le; [lia | apply env_le_refl]] |].
    intros s; apply Mx; lia.
  - exists (S m); rewrite E.
    apply vapp_le; [lia | apply vfst_le; [lia | apply eval_le; [lia | apply cat_le; [exact G | lia]]] |].
    intros s; apply Mx; lia.
Qed.

(** So the function of a split, applied, is related to a computation
    that the function of each branch, applied, is related to, from each
    stage on where the first cofibration selects it. *)
Lemma cper_app_fst_split A E D a u bc v rho x d : cereg E -> cereg rho -> creg x -> cper A E D d d ->
  (forall sigma, entails [] (csubst (dcomp sigma D) a) ->
     cper A (cenv_shift sigma E) (dcomp sigma D)
       (comp_shift sigma (capp (cfst (ceval u rho D)) x)) (comp_shift sigma d)) ->
  (forall sigma, ~ entails [] (csubst (dcomp sigma D) a) ->
     cper A (cenv_shift sigma E) (dcomp sigma D)
       (comp_shift sigma (capp (cfst (ceval v rho D)) x)) (comp_shift sigma d)) ->
  cper A E D (capp (cfst (ceval (tsplit a u bc v) rho D)) x) d.
Proof.
  intros G G0 Rx Dd Hu Hv; pose proof Dd as (l & R & DR & _).
  apply (cper_glue l A E D _ d G (ex_intro _ R DR) (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G0)) Rx) Dd).
  intros sigma; pose proof (rcof_app_fst_split a u bc v rho D x sigma G0 Rx) as Rc.
  destruct (entails_dec [] (csubst (dcomp sigma D) a)) as [Ha | Ha].
  - exists (comp_shift sigma (capp (cfst (ceval u rho D)) x)); split; [exact (Hu sigma Ha) |].
    left; rewrite (decide_complete _ _ Ha) in Rc; exact Rc.
  - exists (comp_shift sigma (capp (cfst (ceval v rho D)) x)); split; [exact (Hv sigma Ha) |].
    left; destruct (decide _ _) eqn:D'; [exact (False_ind _ (Ha (decide_sound _ _ D'))) | exact Rc].
Qed.

(** The function of a pair whose first component is an abstraction,
    applied, is its body under the argument. *)
Lemma ccof_app_fst_pair_lam s w E D x : cereg E -> creg x ->
  ccof (capp (cfst (ceval (pair (lam s) w) E D)) x) (ceval s (ccons x E) D).
Proof.
  intros G Rx.
  refine (ccof_trans _ _ _ (ccof_app _ _ _ _ (creg_fst _ (creg_eval _ _ _ G)) (creg_eval _ _ _ G) Rx Rx
                              (ccof_fst_pair _ _ _ _ G) (ccof_refl _)) _).
  exact (ccof_app_lam _ _ _ _ G Rx).
Qed.

(** The function of the identity equivalence, applied, is its
    argument. *)
Lemma ccof_app_fst_id_equiv A E D x : cereg E -> creg x ->
  ccof (capp (cfst (ceval (id_equiv A) E D)) x) x.
Proof.
  intros G Rx; refine (ccof_trans _ _ _ (ccof_app_fst_pair_lam _ _ _ _ _ G Rx) _).
  exact (ccof_var 0 _ _ (cereg_ccons _ _ Rx G)).
Qed.

(** The function of an evaluated pair, applied, shifted, is the function
    of the pair evaluated at the shifted closure, applied to the
    shifted argument. *)
Lemma ccof_app_fst_shift u E D x sigma : cereg E -> creg x ->
  ccof (comp_shift sigma (capp (cfst (ceval u E D)) x))
    (capp (cfst (ceval u (cenv_shift sigma E) (dcomp sigma D))) (comp_shift sigma x)).
Proof.
  intros G Rx; apply ccof_comp_eq.
  refine (comp_eq_trans _ _ _ (comp_eq_shift_app sigma _ _ Rx) (comp_eq_app _ _ _ _ _ (comp_eq_refl _))).
  exact (comp_eq_trans _ _ _ (comp_eq_shift_fst sigma _) (comp_eq_fst _ _ (comp_eq_shift_eval sigma u E D G))).
Qed.
