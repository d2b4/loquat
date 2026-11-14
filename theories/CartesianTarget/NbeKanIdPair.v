(** Two compositions at identity types reading pairs, in C5's
    completeness model. Under the premises of the Kan predicate at
    [TId A a0 a1] against [TId A' a0' a1'], where the base reads a pair
    and so does the tube at every stage that satisfies the cofibration,
    both compositions read pairs at every stage ([id_reads], by
    NbeIdStab.v's [stab_id_finish]) and keep their heads (NbeIdStab.v's
    [cstab_com_id]). Their pairs' cofibrations hold at the same stages
    ([pair_cofs]): each holds where NbeIdStab.v's [id_end] does, which
    asks the same of both sides since their bases and tubes are related
    at the identity type ([pair_end_iff], [cper_id_end]). Their paths are
    related at the path type ([pair_payload]), each to the left side's
    composition at the path type by NbeIdOutPart.v's
    [cper_id_out_path], the left side's through its premises with itself
    and the right side's through the premises swapped; so, renamed and
    shifted, at every renaming and stage ([pair_paths]). Where a pair's
    cofibration holds, the left side's path is related to [a0] by
    NbeIdLeftPath.v's [id_left_path], and the right side's through the
    left's; neither reads a neutral; so the two compositions are related
    at the identity type ([id_kan_pair]). Part (I3e2) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSumInj.v, two
    compositions at sums reading injections into one part, with a
    pair's path in place of an injection's payload. Departure: a pair
    carries a cofibration, which the two sides must agree on, and the
    relation at an identity type asks the clause of its end [a0].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeKanSelf NbeKanSumInj NbeIdStab NbeIdOutPart NbeIdLeftPath NbeComId
  NbeIdGlue NbeKanPathLaws NbeSemS1indNe.

(** * Paths under renamings *)

Lemma cidpath_ren xi c : comp_eq (cidpath (cren xi c)) (cren xi (cidpath c)).
Proof.
  intros m s; unfold cidpath, vidpath, cren, vren; destruct (c m s); cbn; apply req_refl.
Qed.

(** * Pairs read at every stage *)

(** Where the base and the tube on the cofibration read pairs, a
    composition at an identity type reads one at every stage. *)
Lemma id_reads l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta sigma : cereg rho ->
  ckan_prem l (TId A a0 a1) X' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  (exists cb, cidp (ceval b rho delta) cb) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a -> exists cf, cidp (ctube t rho delta sigma x) cf) ->
  exists cf, cidp (comp_shift sigma (ceval (com (TId A a0 a1) r r' a t b) rho delta)) cf.
Proof.
  intros G P (cb & Hw) Hf.
  apply (cidp_stage _ _ (creg_eval _ _ _ G)).
  pose proof P as (_ & _ & _ & _ & Hb & _).
  assert (Hw' : exists cf, cidp (comp_shift sigma (ceval b rho delta)) cf)
    by (destruct (cper_id_cstab _ _ _ _ _ _ _ G Hb sigma) as (_ & _ & Si);
        destruct (Si cb Hw) as (cf & X & _); exists cf; exact X).
  apply (stab_id_finish A a0 a1 r r' a t b rho delta G sigma).
  - intros _; exact Hw'.
  - intros _ Ha; apply Hf, NbeStageCases.decide_csat, Ha.
  - intros _ _; split; [exact Hw' |].
    intros C HC Ok; apply Hf, (NbeStageCases.face_stage_sat a delta sigma C HC Ok).
Qed.

(** Computations related at an identity type read pairs whose
    cofibrations hold at the identity stage alike. *)
Lemma cper_id_end A a0 a1 E D u v : cereg E -> cper (TId A a0 a1) E D u v ->
  (exists cf, cidp u cf /\ Semantics.sat dvar cf) <-> (exists cf, cidp v cf /\ Semantics.sat dvar cf).
Proof.
  intros G H; split; intros (cf & X & S).
  - destruct (proj1 (cper_id_path _ _ _ _ _ _ _ _ G H X)) as (cf1 & X1 & E1).
    exists cf1; split; [exact X1 | apply (proj2 (E1 dvar)), S].
  - destruct (proj1 (cper_id_path_r _ _ _ _ _ _ _ _ G H X)) as (cf0 & X0 & E0).
    exists cf0; split; [exact X0 | apply (proj2 (E0 dvar)), S].
Qed.

(** * Two compositions reading pairs *)

Section Pair.

Variables (l : nat) (A A' : ty) (a0 a1 a0' a1' : tm) (rho rho' : cenv) (delta : stage)
  (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (cb : cof).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TId A a0 a1) (TId A' a0' a1') rho rho' delta r r1 r' r1' a a' t t' b b')
  (Hw : cidp (ceval b rho delta) cb)
  (Hf : forall sigma x, Semantics.sat (dcomp sigma delta) a -> exists cf, cidp (ctube t rho delta sigma x) cf).

Let Y := TPath (ty_dshift A) a0 a1.
Let Y' := TPath (ty_dshift A') a0' a1'.
Let D1 := dscons (dsubst delta r') delta.
Let L := ceval (com (TId A a0 a1) r r' a t b) rho delta.
Let L' := ceval (com (TId A' a0' a1') r1 r1' a' t' b') rho' delta.

Hypotheses
  (K : forall sigma, ckan_at l (id_line (dcomp sigma delta) A a0 a1) (id_line (dcomp sigma delta) A' a0' a1')
    (id_env b t (cenv_shift sigma rho) (dcomp sigma delta))
    (id_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)) dvar)
  (K0 : forall sigma, ckan_at l (id_line (dcomp sigma delta) A a0 a1) (id_line (dcomp sigma delta) A a0 a1)
    (id_env b t (cenv_shift sigma rho) (dcomp sigma delta))
    (id_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar).

Let Prr := ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P.

(** The right side's base and tube read pairs too. *)
Lemma pair_hw' : exists cb', cidp (ceval b' rho' delta) cb'.
Proof.
  pose proof P as (_ & _ & _ & _ & Hb & _).
  destruct (proj1 (cper_id_path _ _ _ _ _ _ _ _ G Hb Hw)) as (cb' & X & _); exists cb'; exact X.
Qed.

Lemma pair_hf' sigma x : Semantics.sat (dcomp sigma delta) a' -> exists cf, cidp (ctube t' rho' delta sigma x) cf.
Proof.
  intros Hs; pose proof P as (_ & _ & Ea & _ & _ & Ht & _).
  apply (proj2 (Ea sigma)) in Hs; destruct (Hf sigma x Hs) as (cf & X).
  destruct (proj1 (cper_id_path _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (Ht sigma x Hs) X)) as (cf' & X' & _).
  exists cf'; exact X'.
Qed.

(** Where the pair a composition reads has its cofibration hold, read
    alike on both sides. *)
Lemma pair_end_iff tau : id_end r r' a t b rho delta tau <-> id_end r1 r1' a' t' b' rho' delta tau.
Proof.
  pose proof P as (Er & Er' & Ea & _ & Hb & Ht & _).
  unfold id_end; rewrite !(dsubst_dcomp tau delta), <- Er, <- Er'.
  pose proof (cper_id_end _ _ _ _ _ _ _ (cereg_shift tau _ G) (cper_shift _ _ _ _ _ tau G Hb)) as Eb.
  split; intros [(E & X) | (E & Ha & X)].
  - left; split; [exact E | apply Eb, X].
  - pose proof (proj1 (Ea tau) Ha) as Ha'; right; split; [exact E | split; [exact Ha' |]].
    apply (cper_id_end _ _ _ _ _ _ _ (cereg_shift tau _ G) (Ht tau _ Ha)), X.
  - left; split; [exact E | apply Eb, X].
  - pose proof (proj2 (Ea tau) Ha) as Ha'; right; split; [exact E | split; [exact Ha' |]].
    apply (cper_id_end _ _ _ _ _ _ _ (cereg_shift tau _ G) (Ht tau _ Ha')), X.
Qed.

(** At every stage both compositions read pairs, their cofibrations
    holding at the same stages. *)
Lemma pair_cofs sigma : exists cf cf', cidp (comp_shift sigma L) cf /\ cidp (comp_shift sigma L') cf' /\
  cof_iff cf cf'.
Proof.
  destruct (id_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G P (ex_intro _ cb Hw) Hf) as (cf & X).
  destruct (id_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G' Prr pair_hw' pair_hf') as (cf' & X').
  exists cf, cf'; split; [exact X | split; [exact X' |]].
  intros s.
  rewrite (id_end_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P sigma s cf X).
  rewrite (id_end_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' Prr sigma s cf' X').
  apply pair_end_iff.
Qed.

(** The paths are related at the path type. *)
Lemma pair_payload : cper Y rho D1 (cidpath L) (cidpath L').
Proof.
  pose proof P as (Er & Er' & _).
  pose proof (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as Ps.
  pose proof (ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G Ps) as Pll.
  assert (Ks : forall sigma, ckan_at l (id_line (dcomp sigma delta) A' a0' a1') (id_line (dcomp sigma delta) A a0 a1)
    (id_env b' t' (cenv_shift sigma rho') (dcomp sigma delta))
    (id_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar)
    by (intros sigma; apply ckan_at_sym; [apply cereg_id_env, cereg_shift, G
      | apply cereg_id_env, cereg_shift, G' | apply K]).
  destruct pair_hw' as (cb' & Hw').
  pose proof (cper_id_out_path l A A a0 a1 a0 a1 rho rho delta r r r' r' a a t t b b cb G G Pll Hw Hf K0) as O1.
  pose proof (cper_id_out_path l A' A a0' a1' a0 a1 rho' rho delta r1 r r1' r' a' a t' t b' b cb' G' G Ps
    Hw' pair_hf' Ks) as O2.
  assert (C : cteq l Y rho D1 Y' rho' D1)
    by exact (cteq_id_path l _ _ _ _ _ _ _ _ _ _ G G'
      (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P)).
  rewrite <- Er' in O2.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G G' C)) in O2.
  exact (cper_trans _ _ _ _ _ _ G O1 (cper_sym _ _ _ _ _ G O2)).
Qed.

Lemma pair_cl : cteq l (TId A a0 a1) rho D1 (TId A a0 a1) rho D1.
Proof.
  exact (cteq_refl _ _ _ _ _ _ _ G G'
    (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P)).
Qed.

(** So, renamed and shifted, at every renaming and stage. *)
Lemma pair_paths xi sigma : cper Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)
  (cidpath (cren xi (comp_shift sigma L))) (cidpath (cren xi (comp_shift sigma L'))).
Proof.
  assert (GE : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (CY : cteq l Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)
                 Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)).
  { destruct pair_cl as (R0 & D0).
    destruct (teq_id_inv _ _ _ _ _ _ _ _ _ _ _ _ _ D0) as (RA & RP & DA & DP & _).
    exists (RP xi sigma); exact (DP xi sigma). }
  pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G GE CY pair_payload) as PK.
  exact (cper_ext _ _ _ _ _ _ _ GE (comp_eq_sym _ _ (cidpath_ren xi (comp_shift sigma L)))
    (comp_eq_sym _ _ (cidpath_ren xi (comp_shift sigma L')))
    (creg_idpath _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))))
    (creg_idpath _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G')))) PK).
Qed.

(** So the two compositions are related at the identity type. *)
Theorem id_kan_pair : cper (TId A a0 a1) rho D1 L L'.
Proof.
  apply (cper_id_intro l A a0 a1 rho D1 L L' G pair_cl (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  - (* at each renaming and stage, both read pairs, keeping their heads,
       with cofibrations holding alike and related paths *)
    intros xi sigma.
    destruct (pair_cofs sigma) as (cf & cf' & X & X' & E).
    split; [apply cstab_ren, (cstab_com_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P) |].
    split; [apply cstab_ren, (cstab_com_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' Prr) |].
    left; exists cf, cf'; split; [apply cidp_ren, X | split; [apply cidp_ren, X' |]].
    split; [exact E | exact (pair_paths xi sigma)].
  - (* the path where the pair's cofibration holds, for the right side
       through the left's *)
    intros d xi sigma cf Hd X s r0 Hs.
    destruct Hd as [-> | ->]; [exact (id_left_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P xi sigma cf X s r0 Hs) |].
    assert (GE : cereg (cenv_ren xi (cenv_shift (dcomp s sigma) rho))) by (apply cereg_ren, cereg_shift, G).
    destruct (pair_cofs sigma) as (cf0 & cf1 & X0 & X1 & E).
    rewrite (cidp_unique _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G'))) _ _ X X1) in Hs.
    pose proof (id_left_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P xi sigma cf0 X0 s r0 (proj2 (E s) Hs)) as HL.
    pose proof (cper_path_at _ _ _ _ _ _ _ r0 GE (pair_paths xi (dcomp s sigma))) as HP.
    apply (proj1 (cper_dshift _ _ _ r0 _ _ GE)) in HP.
    exact (cper_trans _ _ _ _ _ _ GE (cper_sym _ _ _ _ _ GE HP) HL).
  - (* neither reads a neutral *)
    intros d xi sigma tau m A2 a02 a12 rho2 delta2 e Hd He; exfalso.
    destruct (pair_cofs sigma) as (cf & cf' & X & X' & _).
    destruct Hd as [-> | ->].
    + exact (cidp_cneut _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G))) _ e X
        (NbeReflectSum.cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G) He)).
    + exact (cidp_cneut _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G'))) _ e X'
        (NbeReflectSum.cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G') He)).
Qed.

End Pair.
