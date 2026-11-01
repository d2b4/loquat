(** The Kan predicate of C4's completeness model at the circle (C4's
    Norm, part (n3d8g4), docs/plans/c4-norm.md): two compositions at
    the circle are related stage by stage, as their bases along a
    trivial direction, as their tubes at the target where their
    cofibrations hold, and otherwise as stuck compositions, which
    [s1per_hcom] relates from the premises of composition, at every
    level.

    Source: Written here, following C3's NbeKanS1.v (CartesianCircle),
    unchanged but for its imports, C4's names ([s1per] for C3's [cs1])
    and C4's relation at the circle, which depends on its environment
    and stage: the premises and conclusions are read at [s1_rel]
    through NbeSemS1.v's [cper_s1_iff], as NbeKanBool.v reads [bool].
    Departure: C3's [ckan_s1] finds the right side by induction on it, a
    Glue type on its cofibration reducing to its [T]; as at [bool], C4's
    right sides that only unfold to the circle, Glue types on their
    cofibration and decodings of codes, wait for the predicate at [TEl]
    (part (n3d8g6)), and this file proves the predicate with the circle
    on both sides (the decision of 2026-11-01 on the Kan predicate's
    level and right sides).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanS1Coh,
    CartesianUniverses.NbeSemS1, CartesianUniverses.NbeExtReadings,
    CartesianInterval.Semantics, CartesianInterval.Decision,
    CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision StageCases.
From Loquat.CartesianUniverses Require Export NbeKanS1Coh.
From Loquat.CartesianUniverses Require Import NbeSemS1 NbeExtReadings.
Import ListNotations.

(** * Two compositions *)

Section TwoSides.

Variables (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Er : dsubst delta r = dsubst delta r1) (Er' : dsubst delta r' = dsubst delta r1')
  (Ea : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a')
  (Hb : cper TS1 rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper TS1 (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper TS1 (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

Local Notation c := (ceval (com TS1 r r' a t b) rho delta).
Local Notation c' := (ceval (com TS1 r1 r1' a' t' b') rho' delta).
Local Notation cb := (ceval b rho delta).
Local Notation cb' := (ceval b' rho' delta).

Let Dr sigma : dsubst (dcomp sigma delta) r1 = dsubst (dcomp sigma delta) r.
Proof. rewrite !dsubst_dcomp, Er; reflexivity. Qed.

Let Dr' sigma : dsubst (dcomp sigma delta) r1' = dsubst (dcomp sigma delta) r'.
Proof. rewrite !dsubst_dcomp, Er'; reflexivity. Qed.

Let CB sigma : s1per (comp_shift sigma cb) (comp_shift sigma cb').
Proof. exact (proj2 (proj2 (proj1 (cper_s1_iff _ _ _ _ G) Hb)) sigma). Qed.

Let CT sigma x : Semantics.sat (dcomp sigma delta) a ->
  s1per (ctube t rho delta sigma x) (ctube t' rho' delta sigma x).
Proof. intros Ha; exact (cper_s1_s1per _ _ _ _ (cereg_shift _ _ G) (Ht sigma x Ha)). Qed.

Let CTB sigma : Semantics.sat (dcomp sigma delta) a ->
  s1per (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma cb).
Proof. intros Ha; exact (cper_s1_s1per _ _ _ _ (cereg_shift _ _ G) (Htb sigma Ha)). Qed.

Let CTB' sigma : Semantics.sat (dcomp sigma delta) a ->
  s1per (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma cb').
Proof.
  intros Ha; apply (s1per_trans _ (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)));
    [apply s1per_sym, CT, Ha |].
  exact (s1per_trans _ _ _ (CTB sigma Ha) (CB sigma)).
Qed.

(** Each side's tube and base related to themselves, and its tube at
    the source to its base, as NbeKanS1Read.v's coherence asks. *)
Let HBl k : s1per (comp_shift k cb) (comp_shift k cb).
Proof. exact (s1per_trans _ _ _ (CB k) (s1per_sym _ _ (CB k))). Qed.

Let HBr k : s1per (comp_shift k cb') (comp_shift k cb').
Proof. exact (s1per_trans _ _ _ (s1per_sym _ _ (CB k)) (CB k)). Qed.

Let HTl k x : Semantics.sat (dcomp k delta) a ->
  s1per (ctube t rho delta k x) (ctube t rho delta k x).
Proof. intros Ha; exact (s1per_trans _ _ _ (CT k x Ha) (s1per_sym _ _ (CT k x Ha))). Qed.

Let HTr k x : Semantics.sat (dcomp k delta) a' ->
  s1per (ctube t' rho' delta k x) (ctube t' rho' delta k x).
Proof.
  intros Ha; apply Ea in Ha; exact (s1per_trans _ _ _ (s1per_sym _ _ (CT k x Ha)) (CT k x Ha)).
Qed.

Let HTBr k : Semantics.sat (dcomp k delta) a' ->
  s1per (ctube t' rho' delta k (dsubst (dcomp k delta) r1)) (comp_shift k cb').
Proof. intros Ha; rewrite Dr; apply CTB', Ea, Ha. Qed.

Let Mc sigma := proj1 (creg_shift sigma _ (creg_eval (com TS1 r r' a t b) rho delta G)).
Let Mc' sigma := proj1 (creg_shift sigma _ (creg_eval (com TS1 r1 r1' a' t' b') rho' delta G')).

(** The two compositions are related at every stage. *)
Lemma s1_com_rel sigma : s1per (comp_shift sigma c) (comp_shift sigma c').
Proof.
  destruct (stage_cases r r' a (dcomp sigma delta)) as [E | [(E & Ha) | (E & Ha)]].
  - assert (E1 : dsubst (dcomp sigma delta) r1 = dsubst (dcomp sigma delta) r1')
      by (rewrite Dr, Dr'; exact E).
    exact (s1per_trans _ _ _ (s1_rel_refl r r' a t b rho delta G HBl sigma E)
             (s1per_trans _ _ _ (CB sigma) (s1per_sym _ _ (s1_rel_refl r1 r1' a' t' b' rho' delta G' HBr
                                                         sigma E1)))).
  - pose proof (s1_rel_tube r1 r1' a' t' b' rho' delta G' HTr HTBr sigma (proj1 (Ea sigma) Ha)) as T1.
    rewrite Dr' in T1.
    exact (s1per_trans _ _ _ (s1_rel_tube r r' a t b rho delta G HTl CTB sigma Ha)
             (s1per_trans _ _ _ (CT sigma _ Ha) (s1per_sym _ _ T1))).
  - assert (E1 : dsubst (dcomp sigma delta) r1 <> dsubst (dcomp sigma delta) r1')
      by (rewrite Dr, Dr'; exact E).
    assert (Ha1 : ~ Semantics.sat (dcomp sigma delta) a') by (rewrite <- Ea; exact Ha).
    assert (Hs : forall s, Semantics.sat s (csubst (dcomp sigma delta) a) ->
                 Semantics.sat (dcomp (dcomp s sigma) delta) a)
      by (intros s; apply sat_csubst_dcomp).
    pose proof (cmono_tube_base _ (Mc sigma)) as (MT & MB).
    pose proof (cmono_tube_base _ (Mc' sigma)) as (MT' & MB').
    destruct (s1_coh r r' a t b rho delta G HBl HTl CTB sigma E Ha) as (K & U).
    destruct (s1_coh r1 r1' a' t' b' rho' delta G' HBr HTr HTBr sigma E1 Ha1) as (K' & U').
    rewrite Dr, Dr' in K', U'.
    apply (s1per_hcom _ _ (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
             (csubst (dcomp sigma delta) a) (csubst (dcomp sigma delta) a'));
      [ | | | | | | | exact K | exact U | exact K' | exact U'].
    + exact (s1_chcom _ _ _ _ _ _ _ sigma E Ha).
    + pose proof (s1_chcom r1 r1' a' t' b' rho' delta sigma E1 Ha1) as H1; rewrite Dr, Dr' in H1; exact H1.
    + intros s; rewrite !sat_csubst_dcomp; apply Ea.
    + intros s x Hx.
      exact (s1per_move _ _ _ _ (cmono_shift _ _ MT) (cmono_shift _ _ MT')
               (c1cof_sym _ _ (s1_c1_htube _ _ _ _ _ _ _ G sigma E Ha s x))
               (c1cof_sym _ _ (s1_c1_htube r1 r1' a' t' b' rho' delta G' sigma E1 Ha1 s x))
               (CT _ x (Hs s Hx))).
    + intros s.
      exact (s1per_move _ _ _ _ (cmono_shift _ _ MB) (cmono_shift _ _ MB')
               (c1cof_sym _ _ (s1_c1_hbase _ _ _ _ _ _ _ G sigma E Ha s))
               (c1cof_sym _ _ (s1_c1_hbase _ _ _ _ _ _ _ G' sigma E1 Ha1 s))
               (CB _)).
    + intros s Hx; pose proof (CTB _ (Hs s Hx)) as P; rewrite dsubst_dcomp2 in P.
      exact (s1per_move _ _ _ _ (cmono_shift _ _ MT) (cmono_shift _ _ MB)
               (c1cof_sym _ _ (s1_c1_htube _ _ _ _ _ _ _ G sigma E Ha s _))
               (c1cof_sym _ _ (s1_c1_hbase _ _ _ _ _ _ _ G sigma E Ha s)) P).
    + intros s Hx.
      assert (Hx' : Semantics.sat s (csubst (dcomp sigma delta) a))
        by (rewrite sat_csubst_dcomp, Ea, <- sat_csubst_dcomp; exact Hx).
      pose proof (CTB' _ (Hs s Hx')) as P; rewrite dsubst_dcomp2 in P.
      pose proof (s1_c1_htube r1 r1' a' t' b' rho' delta G' sigma E1 Ha1 s
                    (dsubst s (dsubst (dcomp sigma delta) r))) as T1.
      exact (s1per_move _ _ _ _ (cmono_shift _ _ MT') (cmono_shift _ _ MB')
               (c1cof_sym _ _ T1)
               (c1cof_sym _ _ (s1_c1_hbase _ _ _ _ _ _ _ G' sigma E1 Ha1 s)) P).
Qed.

(** Where the cofibration holds, the left composition is the right
    tube at the target. *)
Lemma s1_com_tube : Semantics.sat delta a -> forall sigma,
  s1per (comp_shift sigma c) (comp_shift sigma (ceval t' rho' (dscons (dsubst delta r') delta))).
Proof.
  intros Ha0 sigma.
  assert (Ha : Semantics.sat (dcomp sigma delta) a) by exact (sat_mono _ sigma _ Ha0).
  assert (Q : comp_eq (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r'))
                (comp_shift sigma (ceval t' rho' (dscons (dsubst delta r') delta)))).
  { apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_shift_eval, G' |].
    apply comp_eq_eval; [apply ceenv_refl |].
    intros [| n]; [apply eq_sym, dsubst_dcomp | reflexivity]. }
  apply (fun H => s1per_ext _ _ H _ _ (comp_eq_refl _) Q).
  destruct (stage_cases r r' a (dcomp sigma delta)) as [E | [(E & _) | (E & Ha')]];
    [| | contradiction].
  - apply (s1per_trans _ _ _ (s1_rel_refl r r' a t b rho delta G HBl sigma E)).
    rewrite <- E; apply (s1per_trans _ _ _ (s1per_sym _ _ (CTB sigma Ha)) (CT sigma _ Ha)).
  - exact (s1per_trans _ _ _ (s1_rel_tube r r' a t b rho delta G HTl CTB sigma Ha) (CT sigma _ Ha)).
Qed.

(** Along a trivial direction, the left composition is the right base. *)
Lemma s1_com_refl : dsubst delta r = dsubst delta r' -> forall sigma,
  s1per (comp_shift sigma c) (comp_shift sigma cb').
Proof.
  intros E0 sigma.
  assert (E : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r')
    by (rewrite !dsubst_dcomp, E0; reflexivity).
  exact (s1per_trans _ _ _ (s1_rel_refl r r' a t b rho delta G HBl sigma E) (CB sigma)).
Qed.

End TwoSides.

(** * The predicate at the circle *)

(** The circle along the line on both sides is Kan, at every level.
    The right sides that only unfold to the circle, Glue types on their
    cofibration and decodings of codes, come with the predicate at
    [TEl] (part (n3d8g6) of C4's Norm). *)
Lemma ckan_at_s1 l rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l TS1 TS1 rho rho' delta.
Proof.
  intros G G' r r1 r' r1' a a' t t' b b' Er Er' Ea _ Hb Ht Htb.
  rewrite !(cper_s1_iff rho (dscons (dsubst delta r') delta) _ _ G).
  split; [| split].
  - split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    exact (s1_com_rel _ _ _ _ _ _ _ _ _ _ _ _ _ G G' Er Er' Ea Hb Ht Htb).
  - intros Ha; split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    intros sigma; eapply s1_com_tube; eassumption.
  - intros E; split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    intros sigma; eapply s1_com_refl; eassumption.
Qed.
