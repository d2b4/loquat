(** Reflection in C4's completeness model at Glue types off their
    cofibration (C4's Norm, part (n3d7b3d2b2), docs/plans/c4-norm.md):
    at a derivation [teq_glue], computations that at each stage read
    one neutral, or are related from that stage on, are related, from
    reflection at the base and at [T] at the later stages where the
    cofibration holds. The part at [T] is reflection there; the
    [unglue]s are related by reflection at the base, since at each
    stage they read the neutral [unglue] (NbeNeUnglue.v), or are
    related there: by the equivalence's function where the
    cofibration holds, and by the derivation's relation at the base
    elsewhere.

    Source: Written here, following C3's NbeGlueGlueRefl.v
    (CartesianCircle), whose [crefl_glue] it restates. Departures:
    - C3's statement at a type quantifies over its closures; C4's is at
      the premises of [teq_glue] and its relation, as NbeReflectPi.v's
      [crefl_pi] is at [teq_pi]'s.
    - Where the cofibration holds, the [unglue]s are cofinal with the
      equivalence's function at their parts (NbeNeUnglue.v's
      [ccof_unglue_on]), and the relation at the base respects
      cofinality (NbePerCof.v's [teq_cof]), where C3's [cper_cle]
      relates them.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNeUnglue,
    CartesianUniverses.NbeReflectPi, CartesianUniverses.NbePerCof,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbeShiftCodes, CartesianInterval.FacesCanon,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Import NbePerCof NbePerExt NbePerSym NbeShiftCodes.
From Loquat.CartesianUniverses Require Export NbeNeUnglue NbeReflectPi.
Import ListNotations.

Section Glue.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * Reflection at a Glue type *)

(** A derivation between a Glue type and itself where its cofibration
    holds is one at its [T]. *)
Lemma teq_glue_on_self a T f B rho delta R : cereg rho -> decide [] (csubst delta a) = true ->
  teq_ l U (TGlue a T f B) rho delta (TGlue a T f B) rho delta R -> teq_ l U T rho delta T rho delta R.
Proof.
  intros G E D; apply (teq_glue_l_inv l U a T f B rho delta T rho delta R E).
  apply (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (teq_glue_l_inv l U _ _ _ _ _ _ _ _ _ _ E D)
           (cereg_mono _ G) (cereg_mono _ G)).
Qed.

(** The part at [T], at a later stage where the cofibration holds. *)
Lemma crefl_glue_at_on a T f B rho delta (RT : stage -> crel) c c' s :
  cereg rho -> creg c -> creg c' ->
  decide [] (csubst (dcomp s delta) a) = true ->
  crefl_at l U T (cenv_shift s rho) (dcomp s delta) (RT s) ->
  (forall sigma,
     (exists e, nterm e /\ cneu l U (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta) c sigma e /\
                cneu l U (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e) \/
     exists R', teq_ l U (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta)
                  (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
                R' (comp_shift sigma c) (comp_shift sigma c')) ->
  RT s (comp_shift s c) (comp_shift s c').
Proof.
  intros Gr Rc Rc' Es FT H.
  apply FT; [apply creg_shift, Rc | apply creg_shift, Rc' |].
  intros tau.
  assert (Et : decide [] (csubst (dcomp (dcomp tau s) delta) a) = true)
    by (rewrite <- decide_assoc; apply decide_dcomp, Es).
  pose proof (cereg_shift (dcomp tau s) _ Gr) as Gs.
  pose proof (cereg_shift tau _ (cereg_shift s _ Gr)) as Gts.
  pose proof (ceenv_sym _ _ (ceenv_shift_comp tau s rho Gr)) as Ee.
  pose proof (dcomp_assoc tau s delta) as Hd.
  destruct (H (dcomp tau s)) as [(e & Ne & N & N') | (R2 & D2 & P2)].
  - left; exists e; split; [exact Ne |].
    split; apply (cneu_ext l U U_creg U_ext _ _ _ _ _ _ _ _ Gs Gts Ee Hd);
      eapply cneu_glue_on; eassumption.
  - right; exists R2.
    pose proof (teq_glue_on_self _ _ _ _ _ _ _ Gs Et D2) as D3.
    destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D3 Gs Gs) as (Mv & X).
    split; [apply Mv; first [exact Gts | exact Ee | exact Hd] |].
    refine (X _ _ _ _ P2 _ _ _ _);
      first [apply comp_eq_sym, comp_eq_shift_comp; assumption
            | apply creg_shift, creg_shift; assumption].
Qed.

Lemma crefl_glue a T f B rho delta T' f' B' rho' delta' (RB0 : crel) (RB RT : stage -> crel) R :
  cereg rho -> cereg rho' ->
  (forall sigma,
     teq_ l U B (cenv_shift sigma rho) (dcomp sigma delta)
       B' (cenv_shift sigma rho') (dcomp sigma delta') (RB sigma)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     teq_ l U T (cenv_shift sigma rho) (dcomp sigma delta)
       T' (cenv_shift sigma rho') (dcomp sigma delta') (RT sigma)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     RT sigma x x' ->
     RB sigma (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')) ->
  releq R (fun c c' => creg c /\ creg c' /\
    RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c') /\
    forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      RT sigma (comp_shift sigma c) (comp_shift sigma c')) ->
  crefl_at l U B rho delta RB0 ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     crefl_at l U T (cenv_shift sigma rho) (dcomp sigma delta) (RT sigma)) ->
  crefl_at l U (TGlue a T f B) rho delta R.
Proof.
  intros Gr Gr' DB DT F HR FB FT c c' Rc Rc' H.
  assert (Pt : forall s, decide [] (csubst (dcomp s delta) a) = true ->
                 RT s (comp_shift s c) (comp_shift s c'))
    by (intros s Es; exact (crefl_glue_at_on _ _ _ _ _ _ _ c c' s Gr Rc Rc' Es (FT s Es) H)).
  apply HR; split; [exact Rc | split; [exact Rc' | split; [| exact Pt]]].
  pose proof (creg_eval f rho delta Gr) as Rf.
  apply FB; [apply creg_unglue; assumption | apply creg_unglue; assumption |].
  intros sigma.
  pose proof (cereg_shift sigma _ Gr) as Gs; pose proof (cereg_shift sigma _ Gr') as Gs'.
  destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Es.
  - (* The cofibration holds at the stage: the [unglue]s are the
       equivalence's function at the parts at [T], which are related
       there, and so related at the base. *)
    right; exists (RB sigma).
    split; [exact (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ (cereg_mono _ Gs) (cereg_mono _ Gs') (DB sigma)) |].
    destruct (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DB sigma) (cereg_mono _ Gs) (cereg_mono _ Gs')))
      as (SB & TB).
    destruct (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DT sigma Es) (cereg_mono _ Gs) (cereg_mono _ Gs')))
      as (ST & TT).
    pose proof (Pt sigma Es) as P.
    pose proof (TT _ _ _ (ST _ _ P) P) as P'.
    pose proof (TB _ _ _ (F sigma Es _ _ P) (SB _ _ (F sigma Es _ _ P'))) as K.
    pose proof (creg_eval f _ (dcomp sigma delta) Gs) as Rfs.
    refine (proj2 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (DB sigma) Gs Gs') _ _ _ _ K _ _ _ _).
    + apply (ccof_trans _ _ _ (ccof_sym _ _ (ccof_unglue_on a (cenv_shift sigma rho) _ _ _ Es Rfs
                                                (creg_shift _ _ Rc)))).
      apply ccof_comp_eq, comp_eq_sym, comp_eq_unglue_shift; assumption.
    + apply (ccof_trans _ _ _ (ccof_sym _ _ (ccof_unglue_on a (cenv_shift sigma rho) _ _ _ Es Rfs
                                                (creg_shift _ _ Rc')))).
      apply ccof_comp_eq, comp_eq_sym, comp_eq_unglue_shift; assumption.
    + apply creg_shift, creg_unglue; assumption.
    + apply creg_shift, creg_unglue; assumption.
  - destruct (H sigma) as [(e & Ne & N & N') | (R2 & D2 & P2)].
    + (* Both read one neutral: the [unglue]s read the neutral [unglue]. *)
      left; exists (unglue (ccanon (csubst (dcomp sigma delta) a)) abort e).
      split; [split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate] |].
      split; [exact (cneu_unglue l U a T f B _ _ _ sigma e _ sigma (proj1 Rc) Es N
                       (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rc) Es))
             | exact (cneu_unglue l U a T f B _ _ _ sigma e _ sigma (proj1 Rc') Es N'
                       (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rc') Es))].
    + (* Related at the stage: the [unglue]s are related at the base. *)
      right.
      destruct (teq_glue_off_inv l U a T f B _ _ _ _ _ _ Es
                  (Es : lhead (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta)) D2)
        as (a2 & T2 & f2 & B2 & RB2 & Eq & _ & DB2 & HR2).
      injection Eq as <- <- <- <-.
      exists RB2; split; [exact DB2 |].
      destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DB2 Gs Gs) as (_ & X).
      refine (X _ _ _ _ (HR2 _ _ P2) _ _ _ _);
        first [apply comp_eq_sym, comp_eq_unglue_shift; assumption
              | apply creg_shift, creg_unglue; assumption].
Qed.

End Glue.
