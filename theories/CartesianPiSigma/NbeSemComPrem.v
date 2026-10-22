(** The premises of Kan composition at [bool] in C1c's completeness
    model, read on computations: a computation that reads at each stage
    what one related at [bool] reads is related in its place; a term at
    an instance of a line reads the line there; a composition at [bool]
    reads equal directions and equivalent cofibrations alike; and the
    semantic premises of [T_com] give the hypotheses of NbeComBool.v's
    [cper_com_bool].

    Source: Written here, following C1b's NbeSemCom.v (CartesianPaths),
    whose premises of composition in the model ([sem_com_premises])
    this file restates for C1c's semantic judgments (NbeSemJudg.v), and
    C1b's NbeComEq.v, whose [vcom_cof] it restates for C1c's evaluation.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeComBool, CartesianPiSigma.NbeSemJudg,
    CartesianPiSigma.NbeSemPath, CartesianPiSigma.NbeSemMotive,
    CartesianPiSigma.NbePlam, CartesianPiSigma.EvalSimilar,
    CartesianPiSigma.EvalStageExt, CartesianPiSigma.SubstLaws,
    CartesianInterval.Faces, CartesianInterval.Semantics,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Faces Semantics.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianPiSigma Require Export NbeComBool NbeSemJudg.
From Loquat.CartesianPiSigma Require Import NbeSemPath NbeSemMotive NbePlam EvalSimilar
  EvalStageExt SubstLaws.
Import ListNotations.

(** * Readings at [bool] *)

(** A regular computation that reads only normal forms, and at each
    stage those of one related at [bool], is related in its place. *)
Lemma cper_bool_move rho delta c d c' : creg d -> (forall m sigma, rnfs (d m sigma)) ->
  (forall sigma x, cnf c sigma x <-> cnf d sigma x) ->
  cper TBool rho delta c c' -> cper TBool rho delta d c'.
Proof.
  intros Rd Bd E (_ & Rc' & Bc & Bc' & N).
  split; [exact Rd | split; [exact Rc' | split; [| split; [exact Bc' |]]]].
  - apply (cbool_cnf c d); [intros s x; apply E | intros s x; apply E | exact Bd | exact Bc].
  - intros sigma; destruct (N sigma) as (x & H & H'); exists x; split; [apply E, H | exact H'].
Qed.

(** A term at an instance [r] of a line reads, at the stage [σ], what
    the line reads at the stage [σ] and the direction [r] there. *)
Lemma cnf_dsubst1 u rho delta sigma r x : cereg rho ->
  cnf (ceval (tm_dsubst1 r u) rho delta) sigma x <->
  cnf (ctube u rho delta sigma (dsubst (dcomp sigma delta) r)) dvar x.
Proof.
  intros G; assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  pose proof (creg_eval (tm_dsubst1 r u) rho delta G) as R.
  pose proof (comp_eq_eval_shift (tm_dsubst1 r u) rho delta sigma G) as E1.
  assert (E2 : forall m,
    rnfo (ceval (tm_dsubst1 r u) (cenv_shift sigma rho) (dcomp sigma delta) m dvar)
    = rnfo (ctube u rho delta sigma (dsubst (dcomp sigma delta) r) m dvar)).
  { intros m; unfold ctube, ceval, tm_dsubst1.
    rewrite (rnfo_sim _ _ (eval_dsubst_sim m u (dscons r dvar) _ _ dvar)).
    apply rnfo_rrel, (proj1 (eval_vrel m)); [| apply seq_sym, seq_dsubst1 | apply seq_refl].
    intros k; apply (proj2 (Gs k)). }
  split; intros H.
  - apply (evnf_ext _ _ _ E2), (cnf_comp_eq _ _ _ _ E1).
    exact (cnf_seq _ _ _ _ R (seq_sym _ _ (dcomp_id_l sigma)) H).
  - apply (cnf_seq _ _ _ _ R (dcomp_id_l sigma)).
    apply (cnf_comp_eq _ _ _ _ (comp_eq_sym _ _ E1)).
    exact (evnf_ext _ _ _ (fun m => eq_sym (E2 m)) H).
Qed.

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
  rewrite (InstanceLaws.decide_iff _ _ Ea').
  destruct (dim_eqb _ _); [apply req_refl |]; destruct (decide [] _); [apply req_refl |].
  unfold rstuck; rewrite (faces_iff _ _ Ea'); apply req_refl.
Qed.

(** * The premises of composition, read on computations *)

Section Premises.

Variables (phi : list cof) (Gamma : list ty) (r : dim) (a : cof) (t t' b b' : tm).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Lemma com_cof_sat sigma : Semantics.sat (dcomp sigma delta) a ->
  Instances.sat (dcomp sigma delta) (a :: phi).
Proof.
  intros Ha; apply Instances.sat_cons; [apply Instances.sat_comp, Hs |].
  apply InstanceLaws.sat_entails_nil, Ha.
Qed.

Lemma com_tube_rel :
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' TBool ->
  forall sigma x, Semantics.sat (dcomp sigma delta) a ->
  cper TBool rho delta (ctube (tm_subst (dlift tau) t) rho delta sigma x)
    (ctube (tm_subst (dlift tau') t') rho' delta sigma x).
Proof.
  intros Ht sigma x Ha; unfold ctube.
  exact (proj2 Ht _ _ _ _ _ (Instances.sat_shift _ x (a :: phi) (com_cof_sat sigma Ha))
    (cereg_shift _ _ G) (cereg_shift _ _ G')
    (csub_per_dlift _ _ _ _ _ _ x (cereg_shift _ _ G) (cereg_shift _ _ G')
       (csub_per_shift _ _ _ _ _ _ sigma G G' E))).
Qed.

(** A term at an instance of the tube's line, where the cofibration
    holds. *)
Lemma com_tube_inst r0 :
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' TBool ->
  Semantics.sat delta a ->
  cper TBool rho delta (ceval (tm_subst tau (tm_dsubst1 r0 t)) rho delta)
    (ceval (tm_subst tau' (tm_dsubst1 r0 t')) rho' delta).
Proof.
  intros Ht Ha.
  assert (Hs1 : Instances.sat delta (a :: phi))
    by (apply Instances.sat_cons; [exact Hs | apply InstanceLaws.sat_entails_nil, Ha]).
  pose proof (proj2 Ht _ _ _ _ _ (Instances.sat_shift _ (dsubst delta r0) (a :: phi) Hs1) G G'
    (csub_per_dlift _ _ _ _ _ _ (dsubst delta r0) G G' E)) as P.
  rewrite !tm_subst_dsubst1; unfold tm_dsubst1.
  refine (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
    (fun m => eval_dsubst_sim m _ _ _ _) (fun m => eval_dsubst_sim m _ _ _ _) _).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G G (ceenv_refl _) (seq_refl _)
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_dsubst1 _ r0))
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_dsubst1 _ r0))
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
Qed.

(** Where the cofibration holds, the tube at the source and the base. *)
Lemma com_adj_rel :
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  forall sigma, Semantics.sat (dcomp sigma delta) a ->
  cper TBool rho delta (ctube (tm_subst (dlift tau) t) rho delta sigma (dsubst (dcomp sigma delta) r))
    (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Proof.
  intros Htb sigma Ha; pose proof (com_cof_sat sigma Ha) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1.
  pose proof (csub_per_shift _ _ _ _ _ _ sigma G G' E) as E1.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 Htb) _ Hs1) G1 (cereg_shift sigma _ G') E1)
    as El.
  pose proof (proj2 Htb _ _ _ _ _ Hs1 G1 G1 El) as P.
  rewrite tm_subst_dsubst1 in P; unfold tm_dsubst1 in P.
  enough (H : cper TBool (cenv_shift sigma rho) (dcomp sigma delta)
                (ctube (tm_subst (dlift tau) t) rho delta sigma (dsubst (dcomp sigma delta) r))
                (comp_shift sigma (ceval (tm_subst tau b) rho delta))) by exact H.
  unfold ctube.
  refine (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _)
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_dsubst1 _ r)))
    (comp_eq_sym _ _ (comp_eq_eval_shift _ rho delta sigma G))
    (creg_eval _ _ _ G1) (creg_shift _ _ (creg_eval _ _ _ G)) _).
  exact (cper_csim_r _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_eval _ _ _ G1)
    (fun m => eval_dsubst_sim m _ _ _ _) (csim_refl _) P).
Qed.

(** Compositions along one direction and under one cofibration, with
    related tubes and bases, the left tube agreeing with its base. *)
Lemma com_bool_rel r' :
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' TBool ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  csem_tm_eq phi Gamma b b' (ty_dsubst1 r TBool) ->
  cper TBool rho delta
    (ceval (com TBool r r' a (tm_subst (dlift tau) t) (tm_subst tau b)) rho delta)
    (ceval (com TBool r r' a (tm_subst (dlift tau') t') (tm_subst tau' b')) rho' delta).
Proof.
  intros Ht Htb Hb; pose proof (proj2 Hb _ _ _ _ _ Hs G G' E) as Pb.
  apply cper_com_bool; [exact G | exact G' | exact Pb | apply com_tube_rel, Ht
                       | apply com_adj_rel, Htb |].
  intros sigma Ha.
  pose proof (com_tube_rel Ht sigma (dsubst (dcomp sigma delta) r) Ha) as T1.
  pose proof (cper_shift TBool rho delta _ _ sigma G Pb) as T3.
  exact (cper_trans TBool rho delta TBool rho delta _ _ _ I
    (cper_sym TBool rho delta TBool rho delta _ _ I T1)
    (cper_trans TBool rho delta TBool rho delta _ _ _ I (com_adj_rel Htb sigma Ha) T3)).
Qed.

End Premises.

(** One side's premises, each related to itself. *)
Lemma com_self phi Gamma r a t b delta tau tau' rho rho' :
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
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
  pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 Hb) _ Hs) G G' E) as El.
  split; [exact (proj2 Hb _ _ _ _ _ Hs G G El) | split].
  - exact (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G El Ht).
  - exact (com_adj_rel _ _ _ _ _ _ _ _ _ _ _ Hs G G El Htb).
Qed.
