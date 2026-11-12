(** The premises of Kan composition in C5's completeness model, read
    on computations: a computation that reads at each stage what one
    related at [bool] reads is related in its place; a composition at
    [bool] reads equal directions and equivalent cofibrations alike;
    and the semantic premises of [T_com] give the tubes related at the
    line, and the tube at the source related to the base, where the
    cofibration holds, as NbeComBool.v's [cper_com_bool] asks them at
    [bool] and the Kan predicate of a later part at any line. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeSemComPrem.v
    (CartesianUniverses), whose header gives the sources.
    Departures: cofibrations that hold at the same stages are decided
    alike (NbeStageCases.v's [decide_sat_iff]) and have one canonical
    form (NbeRbS1.v's [ccanon_sat_iff]), for C4's [decide_iff] and
    [faces_iff]; C5's hypotheses are satisfied at a stage ([csat] of
    NbeSat.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeComBool NbeSemJudg.
From Loquat.CartesianTarget Require Import NbeCperStat NbeSimClo SubstLaws NbeStageCases NbeRbS1.
Import ListNotations.

(** * Readings at [bool] *)

(** A regular computation that reads only normal forms, and at each
    stage those of one related at [bool], is related in its place. *)
Lemma bool_rel_move c d c' : creg d -> (forall m sigma, rnfs (d m sigma)) ->
  (forall sigma x, cnf c sigma x <-> cnf d sigma x) -> bool_rel c c' -> bool_rel d c'.
Proof.
  intros Rd Bd E (_ & Rc' & Bc & Bc' & N).
  split; [exact Rd | split; [exact Rc' | split; [| split; [exact Bc' |]]]].
  - apply (cbool_same d c); [| exact Bd | exact Bc].
    intros sigma; destruct (N sigma) as (x & H & _); exists x; split; [apply E, H | exact H].
  - intros sigma; destruct (N sigma) as (x & H & H'); exists x; split; [apply E, H | exact H'].
Qed.

Lemma cper_bool_move rho delta c d c' : cereg rho -> creg d -> (forall m sigma, rnfs (d m sigma)) ->
  (forall sigma x, cnf c sigma x <-> cnf d sigma x) ->
  cper TBool rho delta c c' -> cper TBool rho delta d c'.
Proof. intros G Rd Bd E; rewrite !(cper_bool_iff _ _ _ _ G); apply bool_rel_move; assumption. Qed.

Lemma cnf_const x rho delta sigma : x = ttrue \/ x = tfalse -> cnf (ceval x rho delta) sigma x.
Proof. intros Hx; exists 1; intros [| m] Hm; [lia |]; destruct Hx as [-> | ->]; reflexivity. Qed.

(** A composition at [bool] reads equal directions and equivalent
    cofibrations alike. *)
Lemma com_bool_cof r r' r1 r1' a a' t b rho delta :
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall theta, Semantics.sat theta (csubst delta a) <-> Semantics.sat theta (csubst delta a')) ->
  comp_eq (ceval (com TBool r r' a t b) rho delta) (ceval (com TBool r1 r1' a' t b) rho delta).
Proof.
  intros E1 E2 Ea [| n] sigma; [apply req_refl |].
  unfold ceval; rewrite !eval_com_bool; cbv zeta.
  rewrite !dsubst_dcomp, E1, E2.
  assert (Ea' : forall theta, Semantics.sat theta (csubst (dcomp sigma delta) a) <->
                              Semantics.sat theta (csubst (dcomp sigma delta) a')).
  { intros theta; unfold dcomp; rewrite <- !csubst_comp, !(sat_csubst theta sigma); apply Ea. }
  rewrite (decide_sat_iff _ _ Ea').
  destruct (dim_eqb _ _); [apply req_refl |]; destruct (decide [] _); [apply req_refl |].
  unfold rstuck, rcom_stuck; rewrite (ccanon_sat_iff _ _ Ea'); apply req_refl.
Qed.

(** * The premises of composition, read on computations *)

Section Premises.

Variables (phi : list cof) (Gamma : list ty) (r : dim) (a : cof) (t t' b b' : tm).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : csat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho') (HG : csem_ctx phi Gamma).

Lemma com_cof_sat sigma : Semantics.sat (dcomp sigma delta) a ->
  csat (dcomp sigma delta) (a :: phi).
Proof.
  intros Ha; apply csat_cons; [apply csat_comp, Hs | exact Ha].
Qed.

Lemma com_tube_rel A :
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  forall sigma x, Semantics.sat (dcomp sigma delta) a ->
  cper (ty_subst (dlift tau) A) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube (tm_subst (dlift tau) t) rho delta sigma x) (ctube (tm_subst (dlift tau') t') rho' delta sigma x).
Proof.
  intros Ht sigma x Ha; unfold ctube.
  exact (proj2 Ht _ _ _ _ _ (csat_shift _ x (a :: phi) (com_cof_sat sigma Ha))
    (cereg_shift _ _ G) (cereg_shift _ _ G')
    (csub_per_dlift _ _ _ _ _ _ x (cereg_shift _ _ G) (cereg_shift _ _ G')
       (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G' E))).
Qed.

(** Where the cofibration holds, the tube at the source and the base. *)
Lemma com_adj_rel A :
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  forall sigma, Semantics.sat (dcomp sigma delta) a ->
  cper (ty_subst (dlift tau) A) (cenv_shift sigma rho)
    (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube (tm_subst (dlift tau) t) rho delta sigma (dsubst (dcomp sigma delta) r))
    (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Proof.
  intros Htb sigma Ha; pose proof (com_cof_sat sigma Ha) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1.
  pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G' E) as E1.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Htb)) Hs1) G1 (cereg_shift sigma _ G') E1)
    as El.
  pose proof (cper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ Htb Hs1 G1 G1 El) as P.
  rewrite tm_subst_dsubst1 in P; unfold tm_dsubst1 in P; unfold ctube.
  refine (cper_ext _ _ _ _ _ _ _ G1
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_dsubst1 _ r)))
    (comp_eq_sym _ _ (comp_eq_shift_eval sigma _ rho delta G))
    (creg_eval _ _ _ G1) (creg_shift _ _ (creg_eval _ _ _ G)) _).
  exact (cper_csim_r _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_eval _ _ _ G1)
    (fun m => eval_dsubst_sim m _ _ _ _) (csim_refl _) P).
Qed.

End Premises.

(** One side's premises, each related to itself. *)
Lemma com_self phi Gamma r a t b delta tau tau' rho rho' :
  csat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TBool) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  cper TBool rho delta (ceval (tm_subst tau b) rho delta) (ceval (tm_subst tau b) rho delta) /\
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper TBool rho delta (ctube (tm_subst (dlift tau) t) rho delta sigma x)
       (ctube (tm_subst (dlift tau) t) rho delta sigma x)) /\
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper TBool rho delta
       (ctube (tm_subst (dlift tau) t) rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval (tm_subst tau b) rho delta))).
Proof.
  intros Hs G G' E Ht Hb Htb.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hb)) Hs) G G' E) as El.
  split; [exact (proj2 Hb _ _ _ _ _ Hs G G El) | split].
  - intros sigma x Ha; apply (cper_bool_iff _ _ _ _ G).
    apply (cper_bool_iff _ (dscons x (dcomp sigma delta)) _ _ (cereg_shift sigma _ G)).
    exact (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G El (proj1 (proj1 Hb)) _ Ht sigma x Ha).
  - intros sigma Ha; apply (cper_bool_iff _ _ _ _ G).
    apply (cper_bool_iff _ (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)) _ _
      (cereg_shift sigma _ G)).
    exact (com_adj_rel _ _ _ _ _ _ _ _ _ _ _ Hs G G El (proj1 (proj1 Hb)) _ Htb sigma Ha).
Qed.
