(** Gluing in C4's completeness model at Glue types off their
    cofibration (C4's Norm, part (n3d7b3d2c), docs/plans/c4-norm.md):
    at a derivation [teq_glue], a computation that at each stage agrees
    with one related to a fixed related computation is related to it,
    from gluing at the base and at [T] at the later stages where the
    cofibration holds. The part at [T] is gluing there; the [unglue]s
    agree, where the cofibration holds at a stage, with the [unglue]
    itself, related by the equivalence's function at the parts at [T],
    and elsewhere with the [unglue] of the computation agreed with.

    Source: Written here, following C3's NbeGlueGlueRefl.v
    (CartesianCircle), whose [cglue_glue] it restates. Departures:
    - C3's statement at a type quantifies over its closures; C4's is at
      the premises of [teq_glue] and its relation, as
      NbeReflectGlue.v's [crefl_glue] is.
    - C3's [cglue_glue] also treats a Glue type whose cofibration
      holds; in C4 that closure unfolds to its [T] ([teq_glue_l]), and
      NbeReflectUnfold.v's [cglue_glue_l] treats it.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflectGlue,
    CartesianUniverses.NbePerCof, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbePerSym, CartesianUniverses.NbeShiftCodes,
    CartesianInterval.FacesCanon, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Import NbePerCof NbePerExt NbePerSym NbeShiftCodes.
From Loquat.CartesianUniverses Require Export NbeReflectGlue.
Import ListNotations.

Section Glue.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * Gluing at a Glue type *)

(** The agreement of [cagree] at a Glue type where its cofibration
    holds is one at its [T]. *)
Lemma cagree_glue_on a T f B rho delta c sigma x : decide [] (csubst delta a) = true ->
  cagree l U (TGlue a T f B) rho delta c sigma x -> cagree l U T rho delta c sigma x.
Proof.
  intros E [Q | (e & N & Nx)]; [left; exact Q | right; exists e; split];
    eapply cneu_glue_on; eassumption.
Qed.

(** The part at [T], at a later stage where the cofibration holds. *)
Lemma cglue_glue_at_on a T f B rho delta (RT : stage -> crel) c d s :
  cereg rho -> creg c -> creg d ->
  decide [] (csubst (dcomp s delta) a) = true ->
  cglue_at l U T (cenv_shift s rho) (dcomp s delta) (RT s) ->
  RT s (comp_shift s d) (comp_shift s d) ->
  (forall sigma, exists x R',
     teq_ l U (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta)
       (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
     R' x (comp_shift sigma d) /\
     cagree l U (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta) c sigma x) ->
  RT s (comp_shift s c) (comp_shift s d).
Proof.
  intros Gr Rc Rd Es GT Pd H.
  apply GT; [apply creg_shift, Rc | exact Pd |].
  intros tau.
  assert (Et : decide [] (csubst (dcomp (dcomp tau s) delta) a) = true)
    by (rewrite <- decide_assoc; apply decide_dcomp, Es).
  pose proof (cereg_shift (dcomp tau s) _ Gr) as Gs.
  pose proof (cereg_shift tau _ (cereg_shift s _ Gr)) as Gts.
  pose proof (ceenv_sym _ _ (ceenv_shift_comp tau s rho Gr)) as Ee.
  pose proof (dcomp_assoc tau s delta) as Hd.
  destruct (H (dcomp tau s)) as (x & R2 & D2 & P2 & A2).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ P2) as (Rx & _).
  pose proof (teq_glue_on_self l U U_creg U_per _ _ _ _ _ _ _ Gs Et D2) as D3.
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D3 Gs Gs) as (Mv & X).
  exists x, R2; split; [apply Mv; first [exact Gts | exact Ee | exact Hd] | split].
  - refine (X _ _ _ _ P2 _ _ _ _);
      first [apply comp_eq_refl | apply comp_eq_sym, comp_eq_shift_comp; assumption
            | exact Rx | apply creg_shift, creg_shift; assumption].
  - exact (cagree_ext l U U_creg U_ext _ _ _ _ _ _ _ _ Gs Gts Ee Hd (cagree_glue_on _ _ _ _ _ _ _ _ _ Et A2)).
Qed.

Lemma cglue_glue a T f B rho delta T' f' B' rho' delta' (RB0 : crel) (RB RT : stage -> crel) R :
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
  cglue_at l U B rho delta RB0 ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cglue_at l U T (cenv_shift sigma rho) (dcomp sigma delta) (RT sigma)) ->
  cglue_at l U (TGlue a T f B) rho delta R.
Proof.
  intros Gr Gr' DB DT F HR GB GT c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & HdB & HdT).
  assert (Pt : forall s, decide [] (csubst (dcomp s delta) a) = true ->
                 RT s (comp_shift s c) (comp_shift s d))
    by (intros s Es; exact (cglue_glue_at_on _ _ _ _ _ _ _ c d s Gr Rc Rd Es (GT s Es) (HdT s Es) H)).
  apply HR; split; [exact Rc | split; [exact Rd | split; [| exact Pt]]].
  pose proof (creg_eval f rho delta Gr) as Rf.
  apply GB; [apply creg_unglue; assumption | exact HdB |].
  intros sigma.
  pose proof (cereg_shift sigma _ Gr) as Gs; pose proof (cereg_shift sigma _ Gr') as Gs'.
  destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Es.
  - (* The cofibration holds at the stage: the [unglue] itself, related
       at the base by the equivalence's function at the parts at [T]. *)
    exists (comp_shift sigma (cunglue a rho delta (ceval f rho delta) c)), (RB sigma).
    split; [exact (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ (cereg_mono _ Gs) (cereg_mono _ Gs') (DB sigma)) |].
    split; [| left; apply rcof_shift_id, creg_unglue; assumption].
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
                                                (creg_shift _ _ Rd)))).
      apply ccof_comp_eq, comp_eq_sym, comp_eq_unglue_shift; assumption.
    + apply creg_shift, creg_unglue; assumption.
    + apply creg_shift, creg_unglue; assumption.
  - (* Off the cofibration: the [unglue] of the computation it agrees
       with, related at the base by that computation's derivation. *)
    destruct (H sigma) as (x & R2 & D2 & P2 & A2).
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ P2) as (Rx & _).
    destruct (teq_glue_off_inv l U a T f B _ _ _ _ _ _ Es
                (Es : lhead (TGlue a T f B) (cenv_shift sigma rho) (dcomp sigma delta)) D2)
      as (a2 & T2 & f2 & B2 & RB2 & Eq & _ & DB2 & HR2).
    injection Eq as <- <- <- <-.
    pose proof (creg_eval f _ (dcomp sigma delta) Gs) as Rfs.
    exists (cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) x), RB2.
    split; [exact (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ (cereg_mono _ Gs) (cereg_mono _ Gs) DB2) |].
    assert (Es' : decide [] (csubst (dcomp dvar (dcomp sigma delta)) a) = false)
      by (rewrite (csubst_seq _ _ a (dcomp_id_l _)); exact Es).
    split.
    + destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DB2 Gs Gs) as (_ & X).
      refine (X _ _ _ _ (HR2 _ _ P2) _ _ _ _);
        first [apply comp_eq_refl | apply comp_eq_sym, comp_eq_unglue_shift; assumption
              | apply creg_unglue; assumption | apply creg_shift, creg_unglue; assumption].
    + destruct A2 as [A2 | (e & N & Nx)].
      * left; refine (rcof_trans _ _ _ (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rc) Es) _).
        refine (rcof_trans _ _ _ (rcof_vunglue _ _ _ _ A2) _);
          [intros m m' Hl; apply (proj1 Rc), Hl | intros m m' Hl; apply (proj1 Rx), Hl |].
        exact (rcof_sym _ _ (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rx) Es')).
      * right; exists (unglue (ccanon (csubst (dcomp sigma delta) a)) abort e); split.
        -- exact (cneu_unglue l U a T f B _ _ _ sigma e _ sigma (proj1 Rc) Es N
                    (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rc) Es)).
        -- exact (cneu_unglue l U a T f B _ _ _ dvar e _ dvar (proj1 Rx) Es Nx
                    (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rx) Es')).
Qed.

End Glue.
