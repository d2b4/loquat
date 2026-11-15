(** The natural numbers' compositions in the relation of C5's gluing
    family (Gluing.v), at a stage where the composition is stuck: the
    reading [rcom_nat] of normal forms of its base and of its tube at the
    clauses of its cofibration is a normal form of the composition
    ([rcom_nat_nf_of]), by induction on the base's normal form. Where the
    base and every clause read zero, the composition equals zero
    ([E_com_zero]); where they read successors, it equals the successor
    of the composition of their predecessors ([E_com_succ]), whose tube is
    the predecessor [tpred] of the tube, by [natrec], since the clauses
    give only each face of the tube as a successor; otherwise it reads the
    neutral composition ([no_com_nat]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingComBool.v ([rstuck_nf_of]
    at [bool]). C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Presupposition NfOfUnique GluingReifyS1 NbeRcomNat.
Import ListNotations.

(** * The predecessor *)

(** [natrec]'s predecessor: zero at zero, [n] at the successor of [n]. *)
Definition tpred (u : tm) : tm := natrec TNat tzero (var 1) u.

(** Its step, the predecessor, index 1. *)
Lemma tpred_step phi Gamma : wf_ctx phi Gamma -> has_ty phi (TNat :: TNat :: Gamma) (var 1) (natrec_step_ty TNat).
Proof.
  intros HG.
  assert (HN : wf_ctx phi (TNat :: Gamma)) by (constructor; [exact HG | apply W_nat, HG]).
  apply T_var; [constructor; [exact HN | apply W_nat, HN] |].
  exact (in_there _ _ _ _ (in_here _ TNat)).
Qed.

Lemma tpred_cong phi Gamma u u' : tm_eq phi Gamma u u' TNat -> tm_eq phi Gamma (tpred u) (tpred u') TNat.
Proof.
  intros E; pose proof (proj2 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ _ _ E) as HG.
  assert (HN : wf_ctx phi (TNat :: Gamma)) by (constructor; [exact HG | apply W_nat, HG]).
  exact (E_natrec _ _ _ _ _ _ _ _ _ _ (W_nat _ _ HN) (TE_refl _ _ _ (W_nat _ _ HN))
    (Typing.E_refl _ _ _ _ (T_zero _ _ HG)) (Typing.E_refl _ _ _ _ (tpred_step _ _ HG)) E).
Qed.

Lemma tpred_succ phi Gamma v : has_ty phi Gamma v TNat -> tm_eq phi Gamma (tpred (tsucc v)) v TNat.
Proof.
  intros Hv; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hv) as HG.
  assert (HN : wf_ctx phi (TNat :: Gamma)) by (constructor; [exact HG | apply W_nat, HG]).
  exact (E_natrec_succ _ _ _ _ _ _ (T_natrec _ _ _ _ _ _ (W_nat _ _ HN) (T_zero _ _ HG) (tpred_step _ _ HG) (T_succ _ _ _ Hv))).
Qed.

Lemma tpred_typed phi Gamma u : has_ty phi Gamma u TNat -> has_ty phi Gamma (tpred u) TNat.
Proof.
  intros Hu; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hu) as HG.
  assert (HN : wf_ctx phi (TNat :: Gamma)) by (constructor; [exact HG | apply W_nat, HG]).
  exact (T_natrec _ _ _ _ _ _ (W_nat _ _ HN) (T_zero _ _ HG) (tpred_step _ _ HG) Hu).
Qed.

(** A term equal to a successor is the successor of its predecessor. *)
Lemma tm_eq_succ_pred phi Gamma u v : tm_eq phi Gamma u (tsucc v) TNat -> tm_eq phi Gamma u (tsucc (tpred u)) TNat.
Proof.
  intros E; pose proof (tm_eq_has_ty _ _ _ _ _ E) as (_ & Hs).
  pose proof (tsucc_inv _ _ _ _ Hs) as Hv.
  refine (E_trans _ _ _ _ _ _ E (E_succ _ _ _ _ (E_sym _ _ _ _ _ _))).
  exact (E_trans _ _ _ _ _ _ (tpred_cong _ _ _ _ E) (tpred_succ _ _ _ Hv)).
Qed.

(** * Normal forms at the natural numbers *)

(** A term with normal form zero is zero, and one with the normal form of a successor
    is the successor of a term with the normal form of its predecessor. *)
Lemma nf_of_zero_eq Gamma u : nf_of Gamma TNat u tzero -> tm_eq [] Gamma u tzero TNat.
Proof.
  intros H; apply (nf_of_unique _ _ _ _ _ H), nf_zero, Typing.E_refl, T_zero.
  exact (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ (nf_of_typed _ _ _ _ H)).
Qed.

Lemma nf_of_succ_inv Gamma u x : nf_of Gamma TNat u (tsucc x) ->
  exists v, tm_eq [] Gamma u (tsucc v) TNat /\ nf_of Gamma TNat v x.
Proof.
  intros H; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & (v & -> & Ew & Hv) & E & _).
  exists v; split; [exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E) Ew) | exact Hv].
Qed.

(** * A stuck composition *)

Section NatStuck.

Variables (Delta : list ty) (r r' : dim) (a : cof).
Hypothesis (Ea : decide [] a = false).

Local Notation Cs := (nf (cshift (ccanon a))).

(** A stuck composition's reading at the natural numbers is a normal form of it. *)
Lemma rcom_nat_nf_of bn : forall t b f x,
  kan_ok [] Delta TNat r r' a t b ->
  (forall C n, In C Cs -> clause_ok C = true -> f C = Some n ->
     nf_of (dctx (face_mgu C) (dshift_ctx Delta)) TNat (tm_dsubst (face_mgu C) t) n) ->
  nf_of Delta TNat b bn -> rcom_nat r r' a f bn = Some x -> nf_of Delta TNat (com TNat r r' a t b) x.
Proof.
  revert bn; assert (Hent : entails [cshift a] (dnf Cs)).
  { apply (proj1 (nf_equiv _ _)); exact (entails_shift [a] _ (proj1 (ccanon_entails a Ea))). }
  assert (Hst : forall bn t b f x, kan_ok [] Delta TNat r r' a t b ->
     (forall C n, In C Cs -> clause_ok C = true -> f C = Some n ->
        nf_of (dctx (face_mgu C) (dshift_ctx Delta)) TNat (tm_dsubst (face_mgu C) t) n) ->
     nf_of Delta TNat b bn -> rcom_stuck TNat r r' a f bn = Some x -> nf_of Delta TNat (com TNat r r' a t b) x).
  { intros bn0 t b f x HK Ht Hb Hu; unfold rcom_stuck in Hu.
    destruct (rsys Cs f) as [T |] eqn:ET; cbn in Hu; [| discriminate]; injection Hu as <-.
    pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
    apply nf_ne_nat, no_com_nat; [exact Hcom | exact (proj1 (ccanon_entails a Ea)) |
      exact (proj2 (ccanon_entails a Ea)) | | exact Hb].
    exact (rsys_nfsys _ TNat _ f _ _ Ht ET). }
  intros bn; induction bn; intros tt bb ff xx HK Ht Hb Hu; cbn [rcom_nat] in Hu; try exact (Hst _ _ _ _ _ HK Ht Hb Hu).
  - (* Zero everywhere: zero. *)
    destruct (sys_forall Cs ff is_zero) eqn:Ez; [| exact (Hst _ _ _ _ _ HK Ht Hb Hu)].
    injection Hu as <-; pose proof HK as (_ & Htt & _).
    apply nf_zero, E_com_zero; [exact (has_ty_kan _ _ _ _ _ _ _ _ HK) | | exact (nf_of_zero_eq _ _ Hb)].
    apply (tm_eq_clauses Cs); [| exact Hent | exact Htt |].
    + intros C HC Hok; destruct (sys_forall_some _ _ _ Ez C HC Hok) as ([] & Ey & Zy); try discriminate.
      exact (nf_of_zero_eq _ _ (Ht C _ HC Hok Ey)).
    + exact (T_zero _ _ (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Htt)).
  - (* Successors everywhere: the successor of the composition of the predecessors. *)
    destruct (sys_forall Cs ff is_succb) eqn:Es; [| exact (Hst _ _ _ _ _ HK Ht Hb Hu)].
    destruct (rcom_nat r r' a (fun C => option_map npred (ff C)) bn) as [u |] eqn:Eu; [| discriminate].
    injection Hu as <-; pose proof HK as (HW & Htt & Hbt & Etb).
    destruct (nf_of_succ_inv _ _ _ Hb) as (b0 & Eb & Hb0).
    assert (Hsucc : forall C, In C Cs -> clause_ok C = true -> exists y v, ff C = Some (tsucc y) /\
              tm_eq [] (dctx (face_mgu C) (dshift_ctx Delta)) (tm_dsubst (face_mgu C) tt) (tsucc v) TNat /\
              nf_of (dctx (face_mgu C) (dshift_ctx Delta)) TNat v y).
    { intros C HC Hok; destruct (sys_forall_some _ _ _ Es C HC Hok) as ([] & Ey & Sy); try discriminate.
      destruct (nf_of_succ_inv _ _ _ (Ht C _ HC Hok Ey)) as (v & Ev & Hv); exists t, v; auto. }
    assert (HK' : kan_ok [] Delta TNat r r' a (tpred tt) (tpred bb)).
    { split; [exact HW |]; split; [exact (tpred_typed _ _ _ Htt) |].
      split; [exact (tpred_typed _ _ _ Hbt) | exact (tpred_cong _ _ _ _ Etb)]. }
    assert (Hbp : nf_of Delta TNat (tpred bb) bn).
    { refine (nf_conv _ _ _ _ _ _ Hb0 (E_sym _ _ _ _ _ (E_trans _ _ _ _ _ _ (tpred_cong _ _ _ _ Eb)
        (tpred_succ _ _ _ (nf_of_typed _ _ _ _ Hb0)))) (TE_refl _ _ _ (W_nat _ _ _))).
      exact (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hbt). }
    assert (Htp : forall C n, In C Cs -> clause_ok C = true -> option_map npred (ff C) = Some n ->
              nf_of (dctx (face_mgu C) (dshift_ctx Delta)) TNat (tm_dsubst (face_mgu C) (tpred tt)) n).
    { intros C n HC Hok En; destruct (Hsucc C HC Hok) as (y & v & Ey & Ev & Hv).
      rewrite Ey in En; injection En as <-.
      refine (nf_conv _ _ _ _ _ _ Hv (E_sym _ _ _ _ _ (E_trans _ _ _ _ _ _ (tpred_cong _ _ _ _ Ev)
        (tpred_succ _ _ _ (nf_of_typed _ _ _ _ Hv)))) (TE_refl _ _ _ (W_nat _ _ _))).
      exact (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ (nf_of_typed _ _ _ _ Hv)). }
    refine (nf_succ _ _ _ _ _ (IHbn _ _ _ _ HK' Htp Hbp Eu)).
    apply E_com_succ; [exact (has_ty_kan _ _ _ _ _ _ _ _ HK) | exact (has_ty_kan _ _ _ _ _ _ _ _ HK') | |
      exact (tm_eq_succ_pred _ _ _ _ Eb)].
    apply (tm_eq_clauses Cs); [| exact Hent | exact Htt | exact (T_succ _ _ _ (tpred_typed _ _ _ Htt))].
    intros C HC Hok; destruct (Hsucc C HC Hok) as (y & v & _ & Ev & _).
    exact (tm_eq_succ_pred _ _ _ _ Ev).
Qed.

End NatStuck.
