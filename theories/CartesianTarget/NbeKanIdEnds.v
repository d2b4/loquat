(** A composition at an identity type related to the right side's base
    and tube, in C5's completeness model. Under the premises of the Kan
    predicate at [TId A a0 a1] against any right side (NbeKan.v's
    [ckan_prem]), along a direction trivial at the composition's stage
    the composition is related to the right side's base
    ([id_kan_base]), and on the cofibration to the right side's tube at
    the target ([id_kan_tube]): by gluing (NbeCperStat.v's
    [cper_glue]), since at every later stage it reads its base along a
    trivial direction and otherwise its tube at the target (NbeComId.v,
    NbeIdLeft.v's [id_left_read_tube]), each related to the right
    side's by the premises. Against an identity type, the right side's
    composition is related to the same by its premises with itself
    (NbeKanSelf.v's [ckan_prem_rr]), so the two compositions are
    related there ([id_kan_ends]). Part (I3e) of C5's Norm
    (docs/plans/c5-norm.md), its first step.

    Source: Written here, following C5's NbeKanSumEnds.v, whose proofs
    read no clause of the sum: only the readings of the composition
    along a trivial direction and on the cofibration change.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeModelInstance NbeComId NbeCperStat NbeKanSelf NbeIdLeft.

(** * The base and the tube of the right side *)

Section Ends.

Variables (l : nat) (A X' : ty) (a0 a1 : tm) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TId A a0 a1) X' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := ceval (com (TId A a0 a1) r r' a t b) rho delta.
Let D1 := dscons (dsubst delta r') delta.

(** A relation at a later stage's target, moved to the shift of the
    composition's target. *)
Lemma id_ends_move tau x y :
  cper (TId A a0 a1) (cenv_shift tau rho) (dscons (dsubst (dcomp tau delta) r') (dcomp tau delta)) x y ->
  cper (TId A a0 a1) (cenv_shift tau rho) (dcomp tau D1) x y.
Proof.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _)
    (seq_sym _ _ (seq_shift_cons _ _ _))).
Qed.

(** Along a trivial direction, the composition reads its base at every
    later stage, so it is related to the right side's base. *)
Theorem id_kan_base : dsubst delta r = dsubst delta r' -> cper (TId A a0 a1) rho D1 L (ceval b' rho' delta).
Proof.
  intros Hr; pose proof P as (_ & _ & _ & _ & Hb & _).
  unfold D1; rewrite <- Hr.
  assert (Hdd : cper (TId A a0 a1) rho (dscons (dsubst delta r) delta) (ceval b' rho' delta) (ceval b' rho' delta))
    by exact (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G Hb) Hb).
  pose proof Hdd as (l0 & R & D & _).
  refine (cper_glue l0 _ _ _ _ _ G (ex_intro _ R D) (creg_eval _ _ _ G) Hdd _).
  intros tau; exists (comp_shift tau (ceval b rho delta)); split; [exact (cper_shift _ _ _ _ _ tau G Hb) | left].
  apply rcof_com_id_base; [exact G |].
  apply Unify.dim_eqb_spec; rewrite !Stages.dsubst_dcomp, Hr; reflexivity.
Qed.

(** On the cofibration, it reads at every later stage its base or its
    tube at the target, so it is related to the right side's tube at
    the target. *)
Theorem id_kan_tube : Semantics.sat delta a -> cper (TId A a0 a1) rho D1 L (ceval t' rho' D1).
Proof.
  intros Ha; pose proof P as (_ & _ & _ & _ & _ & Ht & Htb).
  pose proof (ckan_prem_tube0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Ha) as T0.
  assert (Hdd : cper (TId A a0 a1) rho D1 (ceval t' rho' D1) (ceval t' rho' D1))
    by exact (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G T0) T0).
  pose proof Hdd as (l0 & R & D & _).
  refine (cper_glue l0 _ _ _ _ _ G (ex_intro _ R D) (creg_eval _ _ _ G) Hdd _).
  intros tau.
  assert (Gs : cereg (cenv_shift tau rho)) by (apply cereg_shift, G).
  set (y := dsubst (dcomp tau delta) r').
  assert (Hs : Semantics.sat (dcomp tau delta) a) by exact (sat_mono _ tau _ Ha).
  assert (Q : comp_eq (comp_shift tau (ceval t' rho' D1)) (ctube t' rho' delta tau y)).
  { apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ G')), comp_eq_eval;
      [apply ceenv_refl | apply seq_shift_cons]. }
  (* the tube at the later target, related to the right side's *)
  assert (Ty : cper (TId A a0 a1) (cenv_shift tau rho) (dcomp tau D1) (ctube t rho delta tau y)
                 (comp_shift tau (ceval t' rho' D1))).
  { apply id_ends_move.
    refine (cper_ext _ _ _ _ _ _ _ Gs (comp_eq_refl _) (comp_eq_sym _ _ Q) _ _ (Ht tau y Hs));
      [apply creg_eval, Gs | apply creg_shift, creg_eval, G']. }
  destruct (Unify.dim_eqb (dsubst (dcomp tau delta) r) y) eqn:Hr.
  - (* the base, related to the tube at the source *)
    exists (comp_shift tau (ceval b rho delta)); split;
      [| left; exact (rcof_com_id_base A a0 a1 r r' a t b rho delta tau G Hr)].
    refine (cper_trans _ _ _ _ _ _ Gs _ Ty).
    apply id_ends_move; apply Unify.dim_eqb_spec in Hr; unfold y in *; rewrite <- Hr.
    exact (cper_sym _ _ _ _ _ Gs (Htb tau Hs)).
  - (* the tube at the target *)
    exists (ctube t rho delta tau y); split; [exact Ty | left].
    exact (id_left_read_tube A a0 a1 r r' a t b rho delta G tau Hr (proj2 (NbeStageCases.decide_csat _ _) Hs)).
Qed.

End Ends.

(** * Two compositions at identity types *)

(** Along a trivial direction, or on the cofibration, two compositions
    at identity types are related: each is related to the right side's base or
    tube at the target, the right side's composition through its
    premises with itself, read at the left side. *)
Theorem id_kan_ends l A a0 a1 A' a0' a1' r r1 r' r1' a a' t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_prem l (TId A a0 a1) (TId A' a0' a1') rho rho' delta r r1 r' r1' a a' t t' b b' ->
  dsubst delta r = dsubst delta r' \/ Semantics.sat delta a ->
  cper (TId A a0 a1) rho (dscons (dsubst delta r') delta) (ceval (com (TId A a0 a1) r r' a t b) rho delta)
    (ceval (com (TId A' a0' a1') r1 r1' a' t' b') rho' delta).
Proof.
  intros G G' P H; pose proof P as (Er & Er' & Ea & _).
  pose proof (ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as Prr.
  pose proof (fun u v => cper_teq _ _ _ _ _ _ _ u v G G'
    (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P)) as M.
  destruct H as [Hr | Ha].
  - refine (cper_trans _ _ _ _ _ _ G (id_kan_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P Hr)
      (cper_sym _ _ _ _ _ G _)).
    apply M; rewrite Er'.
    apply (id_kan_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' Prr); rewrite <- Er, <- Er'; exact Hr.
  - refine (cper_trans _ _ _ _ _ _ G (id_kan_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Ha)
      (cper_sym _ _ _ _ _ G _)).
    apply M; rewrite Er'.
    apply (id_kan_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G' Prr).
    apply (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), (Ea dvar),
      (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Ha.
Qed.
