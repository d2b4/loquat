(** The relation at an identity type read at [cper] in C5's completeness
    model, and the pairs a composition at an identity type tests
    persisting. The relation at [TId A a0 a1], read from any derivation
    from it to itself, asks at every renaming and stage [id_at] at the
    relation of the path type under the renamed and shifted
    environment, the path of a pair constant at [a0] where its
    cofibration holds, and the neutral clause there ([cper_id_iff],
    [cper_id_intro]), so a computation related there keeps the heads it
    reads ([cper_id_cstab]). Where a cofibration fails at a stage and a
    tube keeping its heads reads a pair at every consistent clause
    there, it reads one at every later stage that satisfies the
    cofibration ([tube_pair_later]), and so at the consistent clauses
    of every later stage ([tube_clauses_pair_later]), as [vcom_id]
    reads them ([tube_clause_ridpair]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSumLaws.v, its relation
    at a sum read at [cper] and the injections a tube reads at later
    stages.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeRenSumId NbeSubstWk NbeComStage NbeStageCases NbeRbSum.
From Loquat.CartesianTarget Require Export NbeIdRel.
Import ListNotations.

(** * The relation at an identity type *)

(** The relation at an identity type, read from any derivation from it
    to itself, with its clauses at [cper]. *)
Lemma cper_id_iff l A a0 a1 rho delta R c c' : cereg rho ->
  teq l (TId A a0 a1) rho delta (TId A a0 a1) rho delta R ->
  cper (TId A a0 a1) rho delta c c' <-> creg c /\ creg c' /\
    (forall xi sigma, id_at (cper (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho))
                              (dcomp sigma delta))
       (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
    (forall d xi sigma cf, d = c \/ d = c' -> cidp (comp_shift sigma d) cf ->
      forall s r, sat s cf ->
      cper A (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta)
        (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) d))) r)
        (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta))) /\
    (forall d xi sigma tau m A2 a02 a12 rho2 delta2 e, d = c \/ d = c' ->
      d m sigma = RNe (TId A2 a02 a12) rho2 delta2 e ->
      cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
        (ceval a02 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2))
        (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
      cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
        (ceval a12 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2))
        (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
      forall e', nterm e' ->
      cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
        (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect A2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e')).
Proof.
  intros G D; rewrite (cper_iff _ _ _ _ _ _ _ _ c c' G G D).
  destruct (teq_id_inv _ _ _ _ _ _ _ _ _ _ _ _ _ D) as (RA & RP & DA & DP & HR & _).
  rewrite (HR c c').
  assert (Gx : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rho)))
    by (intros xi sigma; apply cereg_ren, cereg_shift, G).
  assert (IA : forall xi sigma, releq (cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
                                  (RA xi sigma))
    by (intros xi sigma x y; exact (cper_iff _ _ _ _ _ _ _ _ _ _ (Gx xi sigma) (Gx xi sigma) (DA xi sigma))).
  assert (IP : forall xi sigma, releq (cper (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho))
                                         (dcomp sigma delta)) (RP xi sigma))
    by (intros xi sigma x y; exact (cper_iff _ _ _ _ _ _ _ _ _ _ (Gx xi sigma) (Gx xi sigma) (DP xi sigma))).
  split; intros (Rc & Rc' & S & K & N); (split; [exact Rc | split; [exact Rc' | split; [| split]]]).
  - intros xi sigma; exact (id_at_mono _ _ _ _ (releq_sym _ _ (IP xi sigma)) (S xi sigma)).
  - intros d xi sigma cf Hd Hc s r Hs; apply IA, (K d xi sigma cf Hd Hc s r Hs).
  - intros d xi sigma tau m A2 a02 a12 rho2 delta2 e Hd He.
    destruct (N d xi sigma tau m A2 a02 a12 rho2 delta2 e Hd He) as (N0 & N1 & NA).
    split; [apply IA, N0 | split; [apply IA, N1 |]]; intros e' Ne; apply IA, NA, Ne.
  - intros xi sigma; exact (id_at_mono _ _ _ _ (IP xi sigma) (S xi sigma)).
  - intros d xi sigma cf Hd Hc s r Hs; apply IA, (K d xi sigma cf Hd Hc s r Hs).
  - intros d xi sigma tau m A2 a02 a12 rho2 delta2 e Hd He.
    destruct (N d xi sigma tau m A2 a02 a12 rho2 delta2 e Hd He) as (N0 & N1 & NA).
    split; [apply IA, N0 | split; [apply IA, N1 |]]; intros e' Ne; apply IA, NA, Ne.
Qed.

(** Related computations at an identity type, read at [cper]. *)
Corollary cper_id_elim A a0 a1 rho delta c c' : cereg rho -> cper (TId A a0 a1) rho delta c c' ->
  (forall xi sigma, id_at (cper (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho))
                            (dcomp sigma delta))
     (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
  (forall d xi sigma cf, d = c \/ d = c' -> cidp (comp_shift sigma d) cf ->
    forall s r, sat s cf ->
    cper A (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta)
      (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) d))) r)
      (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta))) /\
  (forall d xi sigma tau m A2 a02 a12 rho2 delta2 e, d = c \/ d = c' ->
    d m sigma = RNe (TId A2 a02 a12) rho2 delta2 e ->
    cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (ceval a02 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2))
      (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
    cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (ceval a12 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2))
      (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
    forall e', nterm e' ->
    cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
      (creflect A2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e')).
Proof.
  intros G P; pose proof P as (l & R & D & _).
  destruct (proj1 (cper_id_iff _ _ _ _ _ _ _ _ _ G D) P) as (_ & _ & S & K & N).
  split; [exact S | split; assumption].
Qed.

(** Computations related at an identity type, given the identity type's
    equality with itself. *)
Corollary cper_id_intro l A a0 a1 rho delta c c' : cereg rho ->
  cteq l (TId A a0 a1) rho delta (TId A a0 a1) rho delta -> creg c -> creg c' ->
  (forall xi sigma, id_at (cper (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho))
                            (dcomp sigma delta))
     (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) ->
  (forall d xi sigma cf, d = c \/ d = c' -> cidp (comp_shift sigma d) cf ->
    forall s r, sat s cf ->
    cper A (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta)
      (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) d))) r)
      (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta))) ->
  (forall d xi sigma tau m A2 a02 a12 rho2 delta2 e, d = c \/ d = c' ->
    d m sigma = RNe (TId A2 a02 a12) rho2 delta2 e ->
    cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (ceval a02 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2))
      (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
    cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (ceval a12 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2))
      (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
    forall e', nterm e' ->
    cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
      (creflect A2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e')) ->
  cper (TId A a0 a1) rho delta c c'.
Proof.
  intros G (R & D) Rc Rc' S K N; apply (proj2 (cper_id_iff _ _ _ _ _ _ _ _ _ G D)).
  split; [exact Rc | split; [exact Rc' | split; [exact S | split; assumption]]].
Qed.

(** A computation related at an identity type keeps the heads it reads. *)
Corollary cper_id_cstab A a0 a1 rho delta c c' : cereg rho -> cper (TId A a0 a1) rho delta c c' -> cstab c.
Proof.
  intros G P; destruct (cper_id_elim _ _ _ _ _ _ _ G P) as (S & _).
  destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  destruct (S (fun n => n) dvar) as (T & _).
  exact (cstab_ext _ _ (comp_eq_ren_id_dvar c Rc) T).
Qed.

(** * The pairs a composition at an identity type tests, at later stages *)

(** A computation that reads, at each fuel, what another reads up to
    [rrel] reads its pairs, with their cofibrations. *)
Lemma cidp_rrel c d cf : (forall m, rrel (c m dvar) (d m dvar)) -> cidp c cf -> cidp d cf.
Proof.
  intros H (m & p & Hm); specialize (H m); rewrite Hm in H.
  destruct (d m dvar) as [| | | | | | | | | | cf' p' |] eqn:E; cbn [rrel] in H; try contradiction.
  destruct H as (<- & _); exists m, p'; exact E.
Qed.

Section Later.

Variables (a : cof) (t : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (St : forall sigma x, Semantics.sat (dcomp sigma delta) a -> cstab (ctube t rho delta sigma x)).

(** Where the cofibration fails at a stage and the tube at each of its
    consistent clauses there reads a pair, the tube reads one at every
    later stage that satisfies the cofibration, at every dimension. *)
Lemma tube_pair_later sigma : ~ Semantics.sat (dcomp sigma delta) a ->
  (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
     exists cf, cidp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) cf) ->
  forall s y, Semantics.sat (dcomp (dcomp s sigma) delta) a ->
  exists cf, cidp (ctube t rho delta (dcomp s sigma) y) cf.
Proof.
  intros Ea Hf s y Hs.
  assert (Hs1 : Semantics.sat s (csubst (dcomp sigma delta) a)).
  { apply sat_csubst; refine (proj1 (sat_ext _ _ _ _) Hs); intros i.
    apply (dcomp_assoc_seq _ _ _ _ (seq_refl s)). }
  assert (D : decide [] (csubst (dcomp sigma delta) a) = false)
    by (destruct (decide _ _) eqn:D; [apply decide_csat in D; contradiction | reflexivity]).
  destruct (clauses_hit _ s y D Hs1) as (C & HC & Ok & Hsc).
  pose proof (face_stage_sat _ _ _ _ HC Ok) as HaC.
  destruct (St _ (face_mgu C 0) HaC (dscons y s)) as (_ & _ & Sp).
  destruct (Hf C HC Ok) as (cf & Hcf).
  destruct (Sp cf Hcf) as (cf' & P & _).
  assert (Ey : dsubst (dscons y s) (face_mgu C 0) = y)
    by exact (face_mgu_factor C (dscons y s) (dvar 0) Ok Hsc).
  exists cf'; refine (cidp_rrel _ _ _ _ P); intros m; unfold comp_shift, vshift.
  eapply rrel_trans; [apply ctube_stage, G |].
  rewrite dsubst_dcomp, Ey, dsubst_id.
  refine (ctube_seq t rho delta _ _ y m G _ _ _ (seq_refl dvar)).
  intros i; unfold face_stage, dcomp; rewrite !dsubst_comp; apply dsubst_ext; intros j.
  rewrite (dsubst_ext (fun n => dsubst dvar (dscons y s n)) (dscons y s)) by (intros n; apply dsubst_id).
  exact (face_mgu_factor C (dscons y s) (dvar (S j)) Ok Hsc).
Qed.

(** So the tube reads a pair at every consistent clause of the
    cofibration at every later stage. *)
Lemma tube_clauses_pair_later sigma : ~ Semantics.sat (dcomp sigma delta) a ->
  (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
     exists cf, cidp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) cf) ->
  forall s C, In C (stuck_clauses (csubst (dcomp (dcomp s sigma) delta) a)) -> clause_ok C = true ->
  exists cf, cidp (ctube t rho delta (face_stage C (dcomp s sigma)) (face_mgu C 0)) cf.
Proof.
  intros Ea Hf s C HC Ok.
  assert (Q : seq (dcomp (dcomp (fun i => face_mgu C (S i)) s) sigma) (face_stage C (dcomp s sigma)))
    by apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
  assert (Hs : Semantics.sat (dcomp (dcomp (dcomp (fun i => face_mgu C (S i)) s) sigma) delta) a).
  { refine (proj1 (sat_ext _ _ _ _) (face_stage_sat a delta (dcomp s sigma) C HC Ok)); intros i.
    apply (dcomp_seq _ _ _ _ (seq_sym _ _ Q) (seq_refl delta)). }
  destruct (tube_pair_later sigma Ea Hf _ (face_mgu C 0) Hs) as (cf & Hcf).
  exists cf; refine (cidp_rrel _ _ _ _ Hcf); intros m.
  exact (ctube_seq t rho delta _ _ _ m G Q _ _ (seq_refl dvar)).
Qed.

End Later.

(** The tube at a consistent clause reads a pair at the stage at which
    [vcom_id] reads it. *)
Lemma tube_clause_ridpair t rho delta sigma C cf : cereg rho ->
  cidp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) cf ->
  exists m, is_ridpair (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) m
                          (dcomp dvar (face_mgu C))) = true.
Proof.
  intros G (n & p & Hn); exists (S n).
  pose proof (proj1 (com_tube_le n t rho delta sigma (face_mgu C) G)) as L1.
  assert (Hn' : is_ridpair (ctube t rho delta (face_stage C sigma) (face_mgu C 0) n dvar) = true)
    by (rewrite Hn; reflexivity).
  apply (is_ridpair_le rle_order _ _ L1) in Hn'.
  rewrite (is_ridpair_rrel _ _ ((proj2 (creg_eval t _ (dup (dcomp sigma delta))
    (cereg_shift _ _ (cereg_shift _ _ G)))) (S n) _ _ (dcomp_id_l _))).
  refine (is_ridpair_le rle_order _ _ _ Hn'); unfold ceval.
  apply (proj1 (fuel_mono n (S n) (le_S _ _ (le_n n)))); [apply env_le_refl | apply seq_refl].
Qed.
