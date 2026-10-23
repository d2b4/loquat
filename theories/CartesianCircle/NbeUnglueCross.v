(** The interchange of [unglue]s along related equivalences in C3's
    completeness model: where two Glue closures' cofibrations hold at
    the same later stages, and their equivalences' functions send
    related computations at [T] to related ones at the base there, an
    [unglue] along one equivalence relates to the [unglue] along the
    other, as the clause [ich] of NbePerGlue.v's [gteq] asks. The proof
    glues at the base (NbeReify.v's [cglue]): at a stage where the
    cofibration holds, the [unglue]s read the functions applied, and
    elsewhere both read the same [vunglue].

    Source: Written here, following C2's NbeUnglueCross.v (CartesianGlue),
    unchanged; C2's file was written for C2 following C1c's NbeSplit.v
    (CartesianPiSigma), whose [cper_split] relates a split by gluing
    its branches at the stages where each is taken, as these glue the
    [unglue]s at the stages where the cofibration holds and where it
    does not.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeReify, CartesianCircle.NbeSubst,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NbeReify NbeSubst.
Import ListNotations.

(** * [unglue]s along two equivalences where both cofibrations hold *)

Lemma cung_cross_on a f a' f' T B rho delta rho' delta' c sigma :
  cereg rho -> cereg rho' -> creg c ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  decide [] (csubst (dcomp sigma delta') a') = true ->
  cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c) ->
  (forall x x', cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')) ->
  cper B (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (cung a f rho delta c)) (comp_shift sigma (cung a' f' rho' delta' c)).
Proof.
  intros G G' Rc E E' P F.
  pose proof (cereg_shift sigma _ G) as Gs; pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (creg_shift sigma _ Rc) as Rcs.
  refine (cper_ext _ _ _ _ _ _ _ _ _ Gs Gs (ceenv_refl _) (seq_refl _)
    (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ G Rc))
    (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ G' Rc)) _ _ _);
    [apply creg_shift, creg_unglue; [apply creg_eval, G | exact Rc]
    | apply creg_shift, creg_unglue; [apply creg_eval, G' | exact Rc] |].
  refine (cper_cle B _ _ _ _ _ _ _ Gs Gs (cenv_cof_refl _) _ _ _ _ (F _ _ P));
    first [apply ccof_sym, ccof_unglue_on; [assumption | apply creg_eval; assumption | exact Rcs]
          | apply creg_unglue; [apply creg_eval; assumption | exact Rcs]].
Qed.

(** * Gluing [unglue]s along two equivalences *)

Section Cross.

Variables (a : cof) (f : tm) (a' : cof) (f' : tm) (T B : ty) (rho : cenv) (delta : stage)
  (rho' : cenv) (delta' : stage) (B' : ty) (rho0 : cenv) (delta0 : stage).

Hypotheses (G : cereg rho) (G' : cereg rho') (BB : cteq B rho delta B' rho0 delta0)
  (D : forall sigma, decide [] (csubst (dcomp sigma delta) a)
                     = decide [] (csubst (dcomp sigma delta') a'))
  (TT : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq T (cenv_shift sigma rho) (dcomp sigma delta) T (cenv_shift sigma rho) (dcomp sigma delta))
  (FF : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')).

Let U := cung a f rho delta.
Let U' := cung a' f' rho' delta'.

(** At each stage, where the cofibration holds the [unglue]s relate by
    the equivalences' functions, and elsewhere both read the same
    [vunglue]. *)
Lemma cung_cross_stage c sigma : creg c -> ctper a T rho delta c c ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  cper B (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma (U c)) (comp_shift sigma (U' c)).
Proof.
  intros Rc P E; apply cung_cross_on with T; try assumption; [rewrite <- D; exact E | |].
  - apply P, E.
  - apply FF, E.
Qed.

Lemma rcof_cung_off c sigma : creg c ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  rcof (fun m => U c m sigma) (fun m => comp_shift sigma (U' c) m dvar).
Proof.
  intros Rc E; eapply rcof_trans; [apply rcof_cunglue_off; [apply Rc | exact E] |].
  eapply rcof_trans; [apply rcof_sym, rcof_cunglue_off; [apply Rc | rewrite <- D; exact E] |].
  apply rcof_shift_id, creg_unglue; [apply creg_eval, G' | exact Rc].
Qed.

Lemma rcof_cung_off_l c sigma : creg c ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  rcof (fun m => U' c m sigma) (fun m => comp_shift sigma (U c) m dvar).
Proof.
  intros Rc E; eapply rcof_trans; [apply rcof_cunglue_off; [apply Rc | rewrite <- D; exact E] |].
  eapply rcof_trans; [apply rcof_sym, rcof_cunglue_off; [apply Rc | exact E] |].
  apply rcof_shift_id, creg_unglue; [apply creg_eval, G | exact Rc].
Qed.

Let BB0 : cteq B rho delta B rho delta := cteq_refl _ _ _ _ _ _ BB.

(** An [unglue] along the first equivalence relates to its [unglue]
    along the second, given that the second relates to itself; and
    conversely. *)
Lemma cper_cung_glue_r c : creg c -> ctper a T rho delta c c ->
  cper B rho delta (U' c) (U' c) -> cper B rho delta (U c) (U' c).
Proof.
  intros Rc P H.
  apply (cglue B rho delta _ _ G BB0 (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G) Rc) H).
  intros sigma; destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:E.
  - exists (comp_shift sigma (U c)); split; [apply cung_cross_stage; assumption |].
    left; apply rcof_shift_id, creg_unglue; [apply creg_eval, G | exact Rc].
  - exists (comp_shift sigma (U' c)); split; [apply cper_shift; [exact G | exact H] |].
    left; apply rcof_cung_off; assumption.
Qed.

Lemma cper_cung_glue_l c : creg c -> ctper a T rho delta c c ->
  cper B rho delta (U c) (U c) -> cper B rho delta (U' c) (U c).
Proof.
  intros Rc P H.
  apply (cglue B rho delta _ _ G BB0 (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G') Rc) H).
  intros sigma; destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:E.
  - exists (comp_shift sigma (U' c)); split.
    + apply (cper_sym _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma G G BB0)),
        cung_cross_stage; assumption.
    + left; apply rcof_shift_id, creg_unglue; [apply creg_eval, G' | exact Rc].
  - exists (comp_shift sigma (U c)); split; [apply cper_shift; [exact G | exact H] |].
    left; apply rcof_cung_off_l; assumption.
Qed.

(** So the [unglue]s along the two equivalences interchange. *)
Theorem ich_cung : ich (cper B rho delta) (ctper a T rho delta) U U'.
Proof.
  assert (Pr : forall c c', ctper a T rho delta c c' ->
                 ctper a T rho delta c c /\ ctper a T rho delta c' c').
  { intros c c' P; split; intros s E;
      [exact (cper_refl _ _ _ _ _ _ _ _ (TT s E) (P s E))
      | exact (cper_refl_r _ _ _ _ _ _ _ _ (TT s E) (P s E))]. }
  split; intros c c' Rc Rc' H P; destruct (Pr _ _ P) as (P1 & P2).
  - apply (cper_trans _ _ _ _ _ _ _ _ _ BB H).
    apply (cper_sym _ _ _ _ _ _ _ _ BB), cper_cung_glue_l; [exact Rc' | exact P2 |].
    exact (cper_refl_r _ _ _ _ _ _ _ _ BB H).
  - refine (cper_trans _ _ _ _ _ _ _ _ _ BB _ H).
    apply cper_cung_glue_r; [exact Rc | exact P1 |].
    exact (cper_refl _ _ _ _ _ _ _ _ BB H).
Qed.

End Cross.
