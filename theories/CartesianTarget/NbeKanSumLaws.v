(** The relation at a sum read at [cper] in C5's completeness model,
    and the heads a composition at a sum tests persisting. The relation
    at [TSum A B], read from any derivation from it to itself, asks at
    every renaming and stage [sum_at] at the relations of the parts
    under the renamed and shifted environment, and the neutral clause
    there ([cper_sum_iff], [cper_sum_intro]), so a computation related
    there keeps the heads it reads ([cper_sum_cstab]). Where a
    cofibration fails at a stage and a tube keeping its heads reads an
    injection into one part at every consistent clause there, it reads
    one at every later stage that satisfies the cofibration
    ([tube_part_later]), since such a stage factors through the unifier
    of one of the clauses, and so at the consistent clauses of every
    later stage ([tube_clauses_later]), as [vcom_sum] reads them
    ([tube_clause_rpart]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSigmaRel.v and
    NbeKanSigmaLaws.v, their relation at [Σ] read at [cper], and C5's
    NbeComRead.v, its tube at a later stage on the cofibration
    ([com_stuck_hit]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeRenSumId NbeSubstWk NbeRbSum NbeComStage
  NbeComSum NbeStageCases.
From Loquat.CartesianTarget Require Export NbeSumRel.
Import ListNotations.

(** * The relation at a sum *)

(** The relation at a sum, read from any derivation from it to itself,
    with its clauses at [cper]. *)
Lemma cper_sum_iff l A B rho delta R c c' : cereg rho ->
  teq l (TSum A B) rho delta (TSum A B) rho delta R ->
  cper (TSum A B) rho delta c c' <-> creg c /\ creg c' /\
    (forall xi sigma, sum_at (cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
       (cper B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
       (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
    (forall d xi sigma tau m A2 B2 rho2 delta2 e, d = c \/ d = c' ->
      d m sigma = RNe (TSum A2 B2) rho2 delta2 e -> forall e', nterm e' ->
      cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
        (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect A2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e') /\
      cper B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
        (creflect B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect B2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e')).
Proof.
  intros G D; rewrite (cper_iff _ _ _ _ _ _ _ _ c c' G G D).
  destruct (teq_sum_inv _ _ _ _ _ _ _ _ _ _ _ D) as (RA & RB & DA & DB & HR).
  rewrite (HR c c').
  assert (Gx : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rho)))
    by (intros xi sigma; apply cereg_ren, cereg_shift, G).
  assert (IA : forall xi sigma, releq (cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
                                  (RA xi sigma))
    by (intros xi sigma x y; exact (cper_iff _ _ _ _ _ _ _ _ _ _ (Gx xi sigma) (Gx xi sigma) (DA xi sigma))).
  assert (IB : forall xi sigma, releq (cper B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
                                  (RB xi sigma))
    by (intros xi sigma x y; exact (cper_iff _ _ _ _ _ _ _ _ _ _ (Gx xi sigma) (Gx xi sigma) (DB xi sigma))).
  split; intros (Rc & Rc' & S & N); (split; [exact Rc | split; [exact Rc' | split]]).
  - intros xi sigma; exact (sum_at_mono _ _ _ _ _ _ (releq_sym _ _ (IA xi sigma))
      (releq_sym _ _ (IB xi sigma)) (S xi sigma)).
  - intros d xi sigma tau m A2 B2 rho2 delta2 e Hd He e' Ne.
    destruct (N d xi sigma tau m A2 B2 rho2 delta2 e Hd He e' Ne) as (NA & NB).
    split; [apply IA, NA | apply IB, NB].
  - intros xi sigma; exact (sum_at_mono _ _ _ _ _ _ (IA xi sigma) (IB xi sigma) (S xi sigma)).
  - intros d xi sigma tau m A2 B2 rho2 delta2 e Hd He e' Ne.
    destruct (N d xi sigma tau m A2 B2 rho2 delta2 e Hd He e' Ne) as (NA & NB).
    split; [apply IA, NA | apply IB, NB].
Qed.

(** Related computations at a sum, read at [cper]. *)
Corollary cper_sum_elim A B rho delta c c' : cereg rho -> cper (TSum A B) rho delta c c' ->
  (forall xi sigma, sum_at (cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
     (cper B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
     (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
  (forall d xi sigma tau m A2 B2 rho2 delta2 e, d = c \/ d = c' ->
    d m sigma = RNe (TSum A2 B2) rho2 delta2 e -> forall e', nterm e' ->
    cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
      (creflect A2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e') /\
    cper B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (creflect B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
      (creflect B2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e')).
Proof.
  intros G P; pose proof P as (l & R & D & _).
  destruct (proj1 (cper_sum_iff _ _ _ _ _ _ _ _ G D) P) as (_ & _ & S & N); split; assumption.
Qed.

(** Computations related at a sum, given the sum's equality with
    itself. *)
Corollary cper_sum_intro l A B rho delta c c' : cereg rho ->
  cteq l (TSum A B) rho delta (TSum A B) rho delta -> creg c -> creg c' ->
  (forall xi sigma, sum_at (cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
     (cper B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
     (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) ->
  (forall d xi sigma tau m A2 B2 rho2 delta2 e, d = c \/ d = c' ->
    d m sigma = RNe (TSum A2 B2) rho2 delta2 e -> forall e', nterm e' ->
    cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
      (creflect A2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e') /\
    cper B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
      (creflect B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
      (creflect B2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e')) ->
  cper (TSum A B) rho delta c c'.
Proof.
  intros G (R & D) Rc Rc' S N; apply (proj2 (cper_sum_iff _ _ _ _ _ _ _ _ G D)).
  split; [exact Rc | split; [exact Rc' | split; assumption]].
Qed.

(** A computation related at a sum keeps the heads it reads. *)
Corollary cper_sum_cstab A B rho delta c c' : cereg rho -> cper (TSum A B) rho delta c c' -> cstab c.
Proof.
  intros G P; destruct (cper_sum_elim _ _ _ _ _ _ G P) as (S & _).
  destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  destruct (S (fun n => n) dvar) as (T & _).
  exact (cstab_ext _ _ (comp_eq_ren_id_dvar c Rc) T).
Qed.

(** * The heads a composition at a sum tests, at later stages *)

Lemma cpart_iff b c : cpart b c <-> exists m, is_rpart b (c m dvar) = true.
Proof. destruct b; reflexivity. Qed.

Lemma is_rpart_rrel b x y : rrel x y -> is_rpart b x = is_rpart b y.
Proof. destruct b; [apply is_rinl_rrel | apply is_rinr_rrel]. Qed.

(** A computation that reads, at each fuel, what another reads up to
    [rrel] has its heads. *)
Lemma cpart_rrel b c d : (forall m, rrel (c m dvar) (d m dvar)) -> cpart b c -> cpart b d.
Proof.
  intros H; rewrite !cpart_iff; intros (m & Hm); exists m.
  rewrite <- (is_rpart_rrel b _ _ (H m)); exact Hm.
Qed.

Section Later.

Variables (a : cof) (t : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (St : forall sigma x, Semantics.sat (dcomp sigma delta) a -> cstab (ctube t rho delta sigma x)).

(** Where the cofibration fails at a stage and the tube at each of its
    consistent clauses there reads an injection into the part [b], the
    tube reads one at every later stage that satisfies the cofibration,
    at every dimension. *)
Lemma tube_part_later b sigma : ~ Semantics.sat (dcomp sigma delta) a ->
  (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
     cpart b (ctube t rho delta (face_stage C sigma) (face_mgu C 0))) ->
  forall s y, Semantics.sat (dcomp (dcomp s sigma) delta) a ->
  cpart b (ctube t rho delta (dcomp s sigma) y).
Proof.
  intros Ea Hf s y Hs.
  assert (Hs1 : Semantics.sat s (csubst (dcomp sigma delta) a)).
  { apply sat_csubst; refine (proj1 (sat_ext _ _ _ _) Hs); intros i.
    apply (dcomp_assoc_seq _ _ _ _ (seq_refl s)). }
  assert (D : decide [] (csubst (dcomp sigma delta) a) = false)
    by (destruct (decide _ _) eqn:D; [apply decide_csat in D; contradiction | reflexivity]).
  destruct (clauses_hit _ s y D Hs1) as (C & HC & Ok & Hsc).
  pose proof (face_stage_sat _ _ _ _ HC Ok) as HaC.
  destruct (St _ (face_mgu C 0) HaC (dscons y s)) as (Sl & Sr & _).
  assert (P : cpart b (comp_shift (dscons y s) (ctube t rho delta (face_stage C sigma) (face_mgu C 0))))
    by (pose proof (Hf C HC Ok) as Hb; destruct b; [apply Sl, Hb | apply Sr, Hb]).
  assert (Ey : dsubst (dscons y s) (face_mgu C 0) = y)
    by exact (face_mgu_factor C (dscons y s) (dvar 0) Ok Hsc).
  refine (cpart_rrel _ _ _ _ P); intros m; unfold comp_shift, vshift.
  eapply rrel_trans; [apply ctube_stage, G |].
  rewrite dsubst_dcomp, Ey, dsubst_id.
  refine (ctube_seq t rho delta _ _ y m G _ _ _ (seq_refl dvar)).
  intros i; unfold face_stage, dcomp; rewrite !dsubst_comp; apply dsubst_ext; intros j.
  rewrite (dsubst_ext (fun n => dsubst dvar (dscons y s n)) (dscons y s)) by (intros n; apply dsubst_id).
  exact (face_mgu_factor C (dscons y s) (dvar (S j)) Ok Hsc).
Qed.

(** So the tube reads an injection into [b] at every consistent clause
    of the cofibration at every later stage. *)
Lemma tube_clauses_later b sigma : ~ Semantics.sat (dcomp sigma delta) a ->
  (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
     cpart b (ctube t rho delta (face_stage C sigma) (face_mgu C 0))) ->
  forall s C, In C (stuck_clauses (csubst (dcomp (dcomp s sigma) delta) a)) -> clause_ok C = true ->
  cpart b (ctube t rho delta (face_stage C (dcomp s sigma)) (face_mgu C 0)).
Proof.
  intros Ea Hf s C HC Ok.
  assert (Q : seq (dcomp (dcomp (fun i => face_mgu C (S i)) s) sigma) (face_stage C (dcomp s sigma)))
    by apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
  assert (Hs : Semantics.sat (dcomp (dcomp (dcomp (fun i => face_mgu C (S i)) s) sigma) delta) a).
  { refine (proj1 (sat_ext _ _ _ _) (face_stage_sat a delta (dcomp s sigma) C HC Ok)); intros i.
    apply (dcomp_seq _ _ _ _ (seq_sym _ _ Q) (seq_refl delta)). }
  refine (cpart_rrel _ _ _ _ (tube_part_later b sigma Ea Hf _ (face_mgu C 0) Hs)); intros m.
  exact (ctube_seq t rho delta _ _ _ m G Q _ _ (seq_refl dvar)).
Qed.

End Later.

(** The tube at a consistent clause reads an injection into [b] at the
    stage at which [vcom_sum] reads it. *)
Lemma tube_clause_rpart b t rho delta sigma C : cereg rho ->
  cpart b (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) ->
  exists m, is_rpart b (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) m
                          (dcomp dvar (face_mgu C))) = true.
Proof.
  intros G P; apply cpart_iff in P as (n & Hn); exists (S n).
  pose proof (proj1 (com_tube_le n t rho delta sigma (face_mgu C) G)) as L1.
  apply (rle_rpart _ _ _ L1) in Hn.
  rewrite (is_rpart_rrel b _ _ ((proj2 (creg_eval t _ (dup (dcomp sigma delta))
    (cereg_shift _ _ (cereg_shift _ _ G)))) (S n) _ _ (dcomp_id_l _))).
  refine (rle_rpart _ _ _ _ Hn); unfold ceval.
  apply (proj1 (fuel_mono n (S n) (le_S _ _ (le_n n)))); [apply env_le_refl | apply seq_refl].
Qed.
