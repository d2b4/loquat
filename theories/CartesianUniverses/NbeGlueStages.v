(** Two Glue type closures equal in C4's completeness model from their
    facts at each stage, as computations (C4's Norm, part
    (n3d8g7c4b3a), docs/plans/c4-norm.md): where the cofibration holds
    at the closure, by their [T]s ([teq_glue_l], NbePerUnfold.v's
    [teq_glue_r_any]); off it, by a derivation by [teq_glue] built from
    the facts at every later stage, with the relations at the closures
    as its relations ([cteq_glue_off]). NbeSemGlueTy.v's rule of
    formation reads its premises as these facts; the composition in a
    universe meets them at Glue types whose parts are computations.

    Source: Written here, after NbeSemGlueTy.v's [csem_ty_lvl_glue],
    whose proof it states for closures, the premises at a substitution
    becoming hypotheses at every stage.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianUniverses.NbeUnglueCross,
    CartesianUniverses.NbePerLeft, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeUnglueCross.
From Loquat.CartesianUniverses Require Import NbePerLeft NbePerUnfold Equivalences.
Import ListNotations.

(** * The facts at a stage *)

(** The cofibrations hold at the same later stages, and where they
    hold the [T]s are equal, at the level [lT], and the functions of the
    equivalences relate related arguments. *)
Definition cglue_stage_at (lT : nat) (a : cof) (T : ty) (f : tm) (B : ty) (a' : cof) (T' : ty)
  (f' : tm) (rho : cenv) (delta : stage) (rho' : cenv) : Prop :=
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta) a')) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq lT T (cenv_shift sigma rho) (dcomp sigma delta) T' (cenv_shift sigma rho') (dcomp sigma delta)) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta))) x')).

(** Where the cofibration holds at a later stage, the types of
    equivalences are equal, at the level [l], and the equivalences
    related at the left one ([teq_glue]'s clause at the
    equivalences). *)
Definition cglue_equiv_at (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (T' : ty) (f' : tm) (B' : ty)
  (rho : cenv) (delta : stage) (rho' : cenv) : Prop :=
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    cteq l (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta)
      (equiv T' B') (cenv_shift sigma rho') (dcomp sigma delta) /\
    cper (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta)
      (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) (ceval f' (cenv_shift sigma rho') (dcomp sigma delta)).

(** * Equal Glue types *)

Section Glue.

Variables (lT lB : nat) (a : cof) (T : ty) (f : tm) (B : ty) (a' : cof) (T' : ty) (f' : tm) (B' : ty)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').

(** Where the cofibration holds, the Glue types are their [T]s. *)
Lemma cteq_glue_on_intro : decide [] (csubst delta a) = true -> decide [] (csubst delta a') = true ->
  cteq lT T rho delta T' rho' delta ->
  cteq (max lT lB) (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta.
Proof.
  intros Ed Ed' (R & D); exists R; apply teq_glue_l; [exact Ed |].
  exact (teq_glue_r_any _ _ _ _ _ _ _ _ _ (teq_cumu _ _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) D)
           (cereg_mono _ G) _ _ _ Ed').
Qed.

(** Off the cofibration, the Glue types are equal from their bases'
    equality and their facts at every stage. *)
Theorem cteq_glue_off : decide [] (csubst delta a) = false ->
  (forall sigma, cteq lB B (cenv_shift sigma rho) (dcomp sigma delta) B' (cenv_shift sigma rho') (dcomp sigma delta)) ->
  cteq lB B rho delta B' rho' delta ->
  (forall sigma, cglue_stage_at lT a T f B a' T' f' (cenv_shift sigma rho) (dcomp sigma delta)
                   (cenv_shift sigma rho')) ->
  cglue_stage_at lT a T f B a' T' f' rho delta rho' ->
  cglue_equiv_at (max lT lB) a T f B T' f' B' rho delta rho' ->
  cteq (max lT lB) (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta.
Proof.
  intros Ed HBs BB St (D & HTs & FF) HE.
  assert (Ed' : decide [] (csubst delta a') = false).
  { rewrite <- Ed; symmetry; pose proof (D dvar) as D0.
    rewrite !(csubst_seq _ _ _ (dcomp_id_l delta)) in D0; exact D0. }
  pose proof (fun sigma => cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_r lT lB)
    (cereg_shift sigma _ G) (cereg_shift sigma _ G') (HBs sigma)) as BBs.
  assert (BBs0 : forall sigma, cteq lB B (cenv_shift sigma rho) (dcomp sigma delta)
                                 B (cenv_shift sigma rho) (dcomp sigma delta))
    by (intros sigma; exact (cteq_refl _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (HBs sigma))).
  pose proof (cteq_refl _ _ _ _ _ _ _ G G' BB) as BB0.
  eexists; eapply teq_glue with
    (RB0 := cper B rho delta)
    (RB := fun sigma => cper B (cenv_shift sigma rho) (dcomp sigma delta))
    (RT := fun sigma => cper T (cenv_shift sigma rho) (dcomp sigma delta))
    (RT2 := fun sigma s => cper T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
    (RE := fun sigma => cper (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta)).
  - exact Ed.
  - exact Ed'.
  - exact D.
  - exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) G G' BB).
  - exact BBs.
  - intros sigma Es1.
    exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) (cereg_shift _ _ G) (cereg_shift _ _ G')
             (HTs sigma Es1)).
  - intros sigma s1 Es1; destruct (St sigma) as (_ & HTs' & _).
    exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) (cereg_shift _ _ (cereg_shift _ _ G))
             (cereg_shift _ _ (cereg_shift _ _ G')) (HTs' s1 Es1)).
  - exact FF.
  - intros c c' Rc Rc' H P; exact (cper_cung_cross_l _ _ _ _ _ _ _ _ _ _ _ G G' BB0 D FF _ _ Rc Rc' H P).
  - intros c c' Rc Rc' H P; exact (cper_cung_cross_r _ _ _ _ _ _ _ _ _ _ _ G G' BB0 D FF _ _ Rc Rc' H P).
  - intros sigma c c' _ Rc Rc' H P; destruct (St sigma) as (D' & _ & FF').
    exact (cper_cung_cross_l _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
             (BBs0 sigma) D' FF' _ _ Rc Rc' H P).
  - intros sigma c c' _ Rc Rc' H P; destruct (St sigma) as (D' & _ & FF').
    exact (cper_cung_cross_r _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
             (BBs0 sigma) D' FF' _ _ Rc Rc' H P).
  - apply releq_refl.
  - intros sigma Hs; exact (cteq_cper_le _ _ _ _ _ _ _ _ (le_n _) (cereg_shift _ _ G) (cereg_shift _ _ G')
                              (proj1 (HE sigma Hs))).
  - intros sigma Hs; exact (proj2 (HE sigma Hs)).
Qed.

End Glue.
