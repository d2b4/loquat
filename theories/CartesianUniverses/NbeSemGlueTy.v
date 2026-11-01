(** The semantic rules of Glue types in C4's completeness model (C4's
    Norm, part (n3d8f2), docs/plans/c4-norm.md): formation and its
    congruence ([TE_glue], with [W_glue] as a corollary), and a Glue
    type where its cofibration holds ([TE_glue_face]) (NbeSemJudg.v
    states the judgments). Off the cofibration, a derivation by
    [teq_glue] is built from the premises at every later stage, with
    the relations at the closures as its relations, those under the
    cofibration giving the parts at [T] and the equivalences'
    functions where it holds, and NbeUnglueCross.v the interchange of
    [unglue]s at the base.

    Source: Written here, following C3's NbeSemGlueTy.v
    (CartesianCircle), whose rules it restates. C3's file follows C2's
    and C1c's NbeSemForm.v (CartesianPiSigma), whose rules of [Π] and
    [Σ] formation build the relation of closures from the premises at
    every later stage; C1c's follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §4.4 (p. 46). Departures:
    - C3's relation at a Glue type is a clause of [cper]; C4's is a
      derivation by [teq_glue], at a level the premises chose (the
      larger of [T]'s and [B]'s), with [cper] at its parts as its
      relations, as NbeSemForm.v's rules of [Π] and [Σ] formation.
    - Where the cofibration holds, the derivation unfolds both sides
      to their [T] ([teq_glue_l], NbePerUnfold.v's [teq_glue_r_any]).
    - As C3's, the premises under the cofibration, at [a :: φ], are
      used at the later stages where [a] holds, and the rule of
      congruence does not ask Typing.v's premise that the left Glue
      type be well formed.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianInterval.Instances,
    CartesianInterval.Entailment, CartesianUniverses.NbeUnglueCross,
    CartesianUniverses.ComGlueLaws, CartesianUniverses.NbePerLeft,
    CartesianUniverses.NbePerUnfold, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Decision Instances Entailment.
From Loquat.CartesianUniverses Require Export NbeUnglueCross.
From Loquat.CartesianUniverses Require Import ComGlueLaws NbePerLeft NbePerUnfold.
Import ListNotations.

(** * Cofibrations that entail each other *)

Lemma decide_entails_iff phi a a' delta : Instances.sat delta phi ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  decide [] (csubst delta a) = decide [] (csubst delta a').
Proof.
  intros Hs H H'.
  destruct (decide [] (csubst delta a)) eqn:E, (decide [] (csubst delta a')) eqn:E';
    try reflexivity; exfalso.
  - rewrite (decide_complete _ _ (sat_entails _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ E)) H))
      in E'; discriminate.
  - rewrite (decide_complete _ _ (sat_entails _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ E')) H'))
      in E; discriminate.
Qed.

(** * Glue formation and its congruence *)

Section Formation.

Variables (phi : list cof) (Gamma : list ty) (a a' : cof) (T T' : ty) (f f' : tm) (B B' : ty)
  (lT lB : nat).

Hypotheses (Ha : entails (a :: phi) a') (Ha' : entails (a' :: phi) a) (HG : csem_ctx phi Gamma)
  (HT : csem_ty_lvl (a :: phi) Gamma lT T T') (Hf : csem_tm_eq (a :: phi) Gamma f f' (equiv T B))
  (HB : csem_ty_lvl phi Gamma lB B B').

(** What the premises give at a stage: the cofibrations hold at the
    same later stages, and the parts at [T] and the functions of the
    equivalences relate where they hold. *)
Definition csem_glue_stage_at delta tau rho tau' rho' : Prop :=
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta) a')) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq lT (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta)
       (ty_subst tau' T') (cenv_shift sigma rho') (dcomp sigma delta)) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval (tm_subst tau f) (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval (tm_subst tau' f') (cenv_shift sigma rho') (dcomp sigma delta))) x')).

(** They give it at each stage satisfying [φ], under related
    substitutions. *)
Lemma csem_glue_stage delta tau rho tau' rho' :
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  csem_glue_stage_at delta tau rho tau' rho'.
Proof.
  intros Hs G G' E.
  assert (Hss : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    Instances.sat (dcomp sigma delta) (a :: phi)).
  { intros sigma Ed; apply sat_cons; [apply (sat_comp _ sigma _ Hs) | apply decide_sound, Ed]. }
  pose proof (fun sigma => csem_shift _ _ _ _ _ _ _ sigma HG Hs G G' E) as Es.
  split; [| split].
  - intros sigma; apply (decide_entails_iff phi); [apply (sat_comp _ sigma _ Hs) | exact Ha | exact Ha'].
  - intros sigma Ed; apply HT; [apply Hss, Ed | apply cereg_shift, G | apply cereg_shift, G' | apply Es].
  - intros sigma Ed x x' Px;
      apply (cper_equiv_app (ty_subst tau T)); [apply cereg_shift, G | | exact Px].
    rewrite <- ty_subst_equiv.
    apply (proj2 Hf); [apply Hss, Ed | apply cereg_shift, G | apply cereg_shift, G' | apply Es].
Qed.

(** Glue types are equal at the larger of the levels of [T] and [B]. *)
Theorem csem_ty_lvl_glue : csem_ty_lvl phi Gamma (max lT lB) (TGlue a T f B) (TGlue a' T' f' B').
Proof.
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  pose proof (fun sigma => csem_shift _ _ _ _ _ _ _ sigma HG Hs G G' E) as Es.
  assert (Ds : forall delta1, Instances.sat delta1 phi ->
    decide [] (csubst delta1 a) = decide [] (csubst delta1 a'))
    by (intros delta1 Hs1; exact (decide_entails_iff phi a a' delta1 Hs1 Ha Ha')).
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - assert (Ed' : decide [] (csubst delta a') = true) by (rewrite <- (Ds _ Hs); exact Ed).
    destruct (HT _ _ _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ Ed)) G G' E) as (R & D).
    exists R; apply teq_glue_l; [exact Ed |].
    apply (teq_glue_r_any _ _ _ _ _ _ _ _ _ (teq_cumu _ _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) D)
             (cereg_mono _ G) _ _ _ Ed').
  - assert (Ed' : decide [] (csubst delta a') = false) by (rewrite <- (Ds _ Hs); exact Ed).
    pose proof (fun sigma => cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_r lT lB)
      (cereg_shift sigma _ G) (cereg_shift sigma _ G')
      (HB _ _ _ _ _ (sat_comp _ sigma _ Hs) (cereg_shift _ _ G) (cereg_shift _ _ G') (Es sigma)))
      as BBs.
    destruct (csem_glue_stage _ _ _ _ _ Hs G G' E) as (D & HTs & FF).
    pose proof (HB _ _ _ _ _ Hs G G' E) as BB.
    assert (St : forall sigma,
      csem_glue_stage_at (dcomp sigma delta) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho'))
      by (intros sigma; apply csem_glue_stage;
          [apply (sat_comp _ sigma _ Hs) | apply cereg_shift, G | apply cereg_shift, G' | apply Es]).
    assert (BBs0 : forall sigma, cteq lB (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta)
                                   (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta))
      by (intros sigma; exact (cteq_refl _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
            (HB _ _ _ _ _ (sat_comp _ sigma _ Hs) (cereg_shift _ _ G) (cereg_shift _ _ G') (Es sigma)))).
    pose proof (cteq_refl _ _ _ _ _ _ _ G G' BB) as BB0.
    eexists; eapply teq_glue with
      (RB0 := cper (ty_subst tau B) rho delta)
      (RB := fun sigma => cper (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta))
      (RT := fun sigma => cper (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta))
      (RT2 := fun sigma s => cper (ty_subst tau T) (cenv_shift s (cenv_shift sigma rho))
                (dcomp s (dcomp sigma delta))).
    + exact Ed.
    + exact Ed'.
    + exact D.
    + exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) G G' BB).
    + exact BBs.
    + intros sigma Es1.
      exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) (cereg_shift _ _ G) (cereg_shift _ _ G')
               (HTs sigma Es1)).
    + intros sigma s1 Es1; destruct (St sigma) as (_ & HTs' & _).
      exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) (cereg_shift _ _ (cereg_shift _ _ G))
               (cereg_shift _ _ (cereg_shift _ _ G')) (HTs' s1 Es1)).
    + exact FF.
    + intros c c' Rc Rc' H P; exact (cper_cung_cross_l _ _ _ _ _ _ _ _ _ _ _ G G' BB0 D FF _ _ Rc Rc' H P).
    + intros c c' Rc Rc' H P; exact (cper_cung_cross_r _ _ _ _ _ _ _ _ _ _ _ G G' BB0 D FF _ _ Rc Rc' H P).
    + intros sigma c c' _ Rc Rc' H P; destruct (St sigma) as (D' & _ & FF').
      exact (cper_cung_cross_l _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
               (BBs0 sigma) D' FF' _ _ Rc Rc' H P).
    + intros sigma c c' _ Rc Rc' H P; destruct (St sigma) as (D' & _ & FF').
      exact (cper_cung_cross_r _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
               (BBs0 sigma) D' FF' _ _ Rc Rc' H P).
    + apply releq_refl.
Qed.

End Formation.

Corollary csem_ty_glue phi Gamma a a' T T' f f' B B' :
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_ty_eq (a :: phi) Gamma T T' -> csem_tm_eq (a :: phi) Gamma f f' (equiv T B) ->
  csem_ty_eq phi Gamma B B' -> csem_ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B').
Proof.
  intros Ha Ha' (_ & lT & HT) Hf (HG & lB & HB); split; [exact HG |].
  exists (max lT lB); exact (csem_ty_lvl_glue _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' HG HT Hf HB).
Qed.

Corollary csem_wf_glue phi Gamma a T f B :
  csem_wf_ty phi Gamma B -> csem_wf_ty (a :: phi) Gamma T ->
  csem_has_ty (a :: phi) Gamma f (equiv T B) -> csem_wf_ty phi Gamma (TGlue a T f B).
Proof. intros HB HT Hf; apply csem_ty_glue; first [apply entails_head | assumption]. Qed.

(** * A Glue type where its cofibration holds *)

Theorem csem_ty_glue_face phi Gamma a T f B :
  csem_wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  csem_ty_eq phi Gamma (TGlue a T f B) T.
Proof.
  intros (HG & l & HW) Ha; split; [exact HG |]; exists l.
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (HW _ _ _ _ _ Hs G G' E) as W; cbn [ty_subst] in W |- *.
  assert (Ed : decide [] (csubst delta a) = true) by apply decide_complete, (sat_entails _ _ _ Hs Ha).
  destruct (cteq_sym _ _ _ _ _ _ _ G G' W) as (R & D).
  exact (cteq_sym _ _ _ _ _ _ _ G' G (ex_intro _ R (teq_glue_l_inv _ _ _ _ _ _ _ _ _ _ _ _ Ed D))).
Qed.

(** * Examples *)

(** A Glue type along [0 = 1], which never holds, is well formed with
    any equivalence: its parts under the cofibration are absurd. *)
Example csem_wf_glue_never :
  csem_wf_ty [] [] (TGlue (ceq d0 d1) TBool abort TBool).
Proof.
  assert (Hb : entails [ceq d0 d1] cbot)
    by (apply (entails_bot01 _ d0); [apply Entailment.E_refl | apply entails_head]).
  apply csem_wf_glue; [apply csem_bool, csem_ctx_nil | apply csem_ty_absurd | apply csem_tm_absurd];
    first [exact Hb | apply csem_ctx_nil].
Qed.
