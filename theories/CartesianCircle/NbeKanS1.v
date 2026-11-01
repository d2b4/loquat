(** The Kan predicate of C3's completeness model at the circle: two
    compositions at the circle are related stage by stage, as their
    bases along a trivial direction, as their tubes at the target where
    their cofibrations hold, and otherwise as stuck compositions, which
    [cs1_hcom] relates from the premises of composition; a right side
    whose head is the circle along the line is the circle, or a Glue
    type whose cofibration holds along the line.

    Source: Written here, for the circle's clause [cs1] of NbePerS1.v;
    C2's files have no circle. The readings of one composition are
    NbeKanS1Read.v's; the induction on the right side follows C3's
    NbeKanBool.v. The tubes and bases that [cs1_hcom] asks are related
    by the premises of composition at every stage, and its coherence by
    NbeKanS1Coh.v's gluing, so no induction on [cs1] is needed here.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanS1Coh,
    CartesianInterval.Semantics, CartesianInterval.Decision,
    CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision StageCases.
From Loquat.CartesianCircle Require Export NbeKanS1Coh.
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

Let CB sigma : cs1 (comp_shift sigma cb) (comp_shift sigma cb').
Proof. exact (proj2 (proj2 Hb) sigma). Qed.

Let CT sigma x : Semantics.sat (dcomp sigma delta) a ->
  cs1 (ctube t rho delta sigma x) (ctube t' rho' delta sigma x).
Proof. intros Ha; exact (cper_s1_cs1 _ _ _ _ (Ht sigma x Ha)). Qed.

Let CTB sigma : Semantics.sat (dcomp sigma delta) a ->
  cs1 (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma cb).
Proof. intros Ha; exact (cper_s1_cs1 _ _ _ _ (Htb sigma Ha)). Qed.

Let CTB' sigma : Semantics.sat (dcomp sigma delta) a ->
  cs1 (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma cb').
Proof.
  intros Ha; apply (cs1_trans _ (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)));
    [apply cs1_sym, CT, Ha |].
  exact (cs1_trans _ _ _ (CTB sigma Ha) (CB sigma)).
Qed.

(** Each side's tube and base related to themselves, and its tube at
    the source to its base, as NbeKanS1Read.v's coherence asks. *)
Let HBl k : cs1 (comp_shift k cb) (comp_shift k cb).
Proof. exact (cs1_trans _ _ _ (CB k) (cs1_sym _ _ (CB k))). Qed.

Let HBr k : cs1 (comp_shift k cb') (comp_shift k cb').
Proof. exact (cs1_trans _ _ _ (cs1_sym _ _ (CB k)) (CB k)). Qed.

Let HTl k x : Semantics.sat (dcomp k delta) a ->
  cs1 (ctube t rho delta k x) (ctube t rho delta k x).
Proof. intros Ha; exact (cs1_trans _ _ _ (CT k x Ha) (cs1_sym _ _ (CT k x Ha))). Qed.

Let HTr k x : Semantics.sat (dcomp k delta) a' ->
  cs1 (ctube t' rho' delta k x) (ctube t' rho' delta k x).
Proof.
  intros Ha; apply Ea in Ha; exact (cs1_trans _ _ _ (cs1_sym _ _ (CT k x Ha)) (CT k x Ha)).
Qed.

Let HTBr k : Semantics.sat (dcomp k delta) a' ->
  cs1 (ctube t' rho' delta k (dsubst (dcomp k delta) r1)) (comp_shift k cb').
Proof. intros Ha; rewrite Dr; apply CTB', Ea, Ha. Qed.

Let Mc sigma := proj1 (creg_shift sigma _ (creg_eval (com TS1 r r' a t b) rho delta G)).
Let Mc' sigma := proj1 (creg_shift sigma _ (creg_eval (com TS1 r1 r1' a' t' b') rho' delta G')).

(** The two compositions are related at every stage. *)
Lemma s1_com_rel sigma : cs1 (comp_shift sigma c) (comp_shift sigma c').
Proof.
  destruct (stage_cases r r' a (dcomp sigma delta)) as [E | [(E & Ha) | (E & Ha)]].
  - assert (E1 : dsubst (dcomp sigma delta) r1 = dsubst (dcomp sigma delta) r1')
      by (rewrite Dr, Dr'; exact E).
    exact (cs1_trans _ _ _ (s1_rel_refl r r' a t b rho delta G HBl sigma E)
             (cs1_trans _ _ _ (CB sigma) (cs1_sym _ _ (s1_rel_refl r1 r1' a' t' b' rho' delta G' HBr
                                                         sigma E1)))).
  - pose proof (s1_rel_tube r1 r1' a' t' b' rho' delta G' HTr HTBr sigma (proj1 (Ea sigma) Ha)) as T1.
    rewrite Dr' in T1.
    exact (cs1_trans _ _ _ (s1_rel_tube r r' a t b rho delta G HTl CTB sigma Ha)
             (cs1_trans _ _ _ (CT sigma _ Ha) (cs1_sym _ _ T1))).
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
    apply (cs1_hcom _ _ (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
             (csubst (dcomp sigma delta) a) (csubst (dcomp sigma delta) a'));
      [ | | | | | | | exact K | exact U | exact K' | exact U'].
    + exact (s1_chcom _ _ _ _ _ _ _ sigma E Ha).
    + pose proof (s1_chcom r1 r1' a' t' b' rho' delta sigma E1 Ha1) as H1; rewrite Dr, Dr' in H1; exact H1.
    + intros s; rewrite !sat_csubst_dcomp; apply Ea.
    + intros s x Hx.
      exact (cs1_move _ _ _ _ (cmono_shift _ _ MT) (cmono_shift _ _ MT')
               (c1cof_sym _ _ (s1_c1_htube _ _ _ _ _ _ _ G sigma E Ha s x))
               (c1cof_sym _ _ (s1_c1_htube r1 r1' a' t' b' rho' delta G' sigma E1 Ha1 s x))
               (CT _ x (Hs s Hx))).
    + intros s.
      exact (cs1_move _ _ _ _ (cmono_shift _ _ MB) (cmono_shift _ _ MB')
               (c1cof_sym _ _ (s1_c1_hbase _ _ _ _ _ _ _ G sigma E Ha s))
               (c1cof_sym _ _ (s1_c1_hbase _ _ _ _ _ _ _ G' sigma E1 Ha1 s))
               (CB _)).
    + intros s Hx; pose proof (CTB _ (Hs s Hx)) as P; rewrite dsubst_dcomp2 in P.
      exact (cs1_move _ _ _ _ (cmono_shift _ _ MT) (cmono_shift _ _ MB)
               (c1cof_sym _ _ (s1_c1_htube _ _ _ _ _ _ _ G sigma E Ha s _))
               (c1cof_sym _ _ (s1_c1_hbase _ _ _ _ _ _ _ G sigma E Ha s)) P).
    + intros s Hx.
      assert (Hx' : Semantics.sat s (csubst (dcomp sigma delta) a))
        by (rewrite sat_csubst_dcomp, Ea, <- sat_csubst_dcomp; exact Hx).
      pose proof (CTB' _ (Hs s Hx')) as P; rewrite dsubst_dcomp2 in P.
      pose proof (s1_c1_htube r1 r1' a' t' b' rho' delta G' sigma E1 Ha1 s
                    (dsubst s (dsubst (dcomp sigma delta) r))) as T1.
      exact (cs1_move _ _ _ _ (cmono_shift _ _ MT') (cmono_shift _ _ MB')
               (c1cof_sym _ _ T1)
               (c1cof_sym _ _ (s1_c1_hbase _ _ _ _ _ _ _ G' sigma E1 Ha1 s)) P).
Qed.

(** Where the cofibration holds, the left composition is the right
    tube at the target. *)
Lemma s1_com_tube : Semantics.sat delta a -> forall sigma,
  cs1 (comp_shift sigma c) (comp_shift sigma (ceval t' rho' (dscons (dsubst delta r') delta))).
Proof.
  intros Ha0 sigma.
  assert (Ha : Semantics.sat (dcomp sigma delta) a) by exact (sat_mono _ sigma _ Ha0).
  assert (Q : comp_eq (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r'))
                (comp_shift sigma (ceval t' rho' (dscons (dsubst delta r') delta)))).
  { apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_eval_shift, G' |].
    apply comp_eq_eval; [apply ceenv_refl |].
    intros [| n]; [apply eq_sym, dsubst_dcomp | reflexivity]. }
  apply (cs1_comp_eq _ _ _ _ (comp_eq_refl _) Q).
  destruct (stage_cases r r' a (dcomp sigma delta)) as [E | [(E & _) | (E & Ha')]];
    [| | contradiction].
  - apply (cs1_trans _ _ _ (s1_rel_refl r r' a t b rho delta G HBl sigma E)).
    rewrite <- E; apply (cs1_trans _ _ _ (cs1_sym _ _ (CTB sigma Ha)) (CT sigma _ Ha)).
  - exact (cs1_trans _ _ _ (s1_rel_tube r r' a t b rho delta G HTl CTB sigma Ha) (CT sigma _ Ha)).
Qed.

(** Along a trivial direction, the left composition is the right base. *)
Lemma s1_com_refl : dsubst delta r = dsubst delta r' -> forall sigma,
  cs1 (comp_shift sigma c) (comp_shift sigma cb').
Proof.
  intros E0 sigma.
  assert (E : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r')
    by (rewrite !dsubst_dcomp, E0; reflexivity).
  exact (cs1_trans _ _ _ (s1_rel_refl r r' a t b rho delta G HBl sigma E) (CB sigma)).
Qed.

End TwoSides.

(** * The predicate at the circle *)

Lemma ckan_at_s1 rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at TS1 TS1 rho rho' delta.
Proof.
  intros G G' r r1 r' r1' a a' t t' b b' Er Er' Ea _ Hb Ht Htb.
  split; [| split].
  - split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    exact (s1_com_rel _ _ _ _ _ _ _ _ _ _ _ _ _ G G' Er Er' Ea Hb Ht Htb).
  - intros Ha; split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    intros sigma; eapply s1_com_tube; eassumption.
  - intros E; split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    intros sigma; eapply s1_com_refl; eassumption.
Qed.

(** A right side whose head is the circle along the line is the
    circle, or a Glue type whose cofibration holds along the line. *)
Theorem ckan_s1 : ckan TS1.
Proof.
  intros A'; induction A' as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | c T IHT f B IHB |];
    intros rho rho' delta G G'; [| | | | | exact (ckan_at_s1 _ _ _ G G')].
  1-4: intros r r1 r' r1' a a' t t' b b' Er Er' Ea HA; specialize (HA dvar d0);
       simpl in HA; contradiction.
  destruct (decide [] (csubst delta (call c))) eqn:Hc;
    [exact (ckan_at_glue_r _ _ _ _ _ _ _ _ G G' Hc (IHT _ _ _ G G')) |].
  exact (ckan_at_glue_off TS1 _ _ _ _ _ _ _ I Hc).
Qed.
