(** The coherence of one composition at the circle in C4's completeness
    model (C4's Norm, part (n3d8g4), docs/plans/c4-norm.md): given its
    tube and base related to themselves, and its tube at the source to
    its base, the composition is related by gluing (NbeReflectS1.v's
    [s1per_glue]) to its base along a trivial direction and to its tube
    at the target where its cofibration holds, and is otherwise
    coherent as [s1per_hcom] asks ([s1_coh]).

    Source: Written here, following C3's NbeKanS1Coh.v
    (CartesianCircle), unchanged but for its imports and C4's names:
    C3's [cs1] and [cs1_glue] are [s1per] and [s1per_glue], and where
    C3 moves [cs1] along similar computations ([cs1_sim_r], with
    [comp_eq_csim]) this file moves [s1per] along equal ones
    (NbeExtReadings.v's [s1per_ext], [chcom_ext], [chtube_ext] and
    [chbase_ext]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanS1Read,
    CartesianUniverses.NbeReflectS1, CartesianUniverses.NbeExtReadings,
    CartesianInterval.Semantics, CartesianInterval.Decision,
    CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision StageCases.
From Loquat.CartesianUniverses Require Export NbeKanS1Read.
From Loquat.CartesianUniverses Require Import NbeReflectS1 NbeExtReadings.
Import ListNotations.

(** * Coherence of one composition *)

Section OneSide.

Variables (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage).
Hypothesis (G : cereg rho).

Local Notation c := (ceval (com TS1 r r' a t b) rho delta).
Local Notation cb := (ceval b rho delta).

Lemma c0cof_shift2 c0 k sigma x : creg c0 -> c0cof (comp_shift (dcomp k sigma) c0) x ->
  c0cof (comp_shift k (comp_shift sigma c0)) x.
Proof.
  intros R (L1 & L2).
  assert (Q : seq (dcomp (dcomp dvar k) sigma) (dcomp dvar (dcomp k sigma)))
    by (eapply seq_trans; [apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]
                          | apply seq_sym, dcomp_id_l]).
  split; intros m; [destruct (L1 m) as (m' & V) | destruct (L2 m) as (m' & V)]; exists m';
    eapply rle_trans; try exact V;
    [exact (creg_rle c0 m _ _ R Q) | exact (creg_rle c0 m' _ _ R (seq_sym _ _ Q))].
Qed.

(** Given the tube and base related to themselves, and the tube at the
    source to the base, the composition is related to its base at each
    stage along a trivial direction, to its tube at the target at each
    stage where its cofibration holds, and is coherent elsewhere, by
    gluing (NbeGlueS1.v): at each later stage it is still its base, or
    its tube, or its base again. *)
Section Coherent.

Hypotheses
  (HB : forall k, s1per (comp_shift k cb) (comp_shift k cb))
  (HT : forall k x, Semantics.sat (dcomp k delta) a ->
     s1per (ctube t rho delta k x) (ctube t rho delta k x))
  (HTB : forall k, Semantics.sat (dcomp k delta) a ->
     s1per (ctube t rho delta k (dsubst (dcomp k delta) r)) (comp_shift k cb)).

Let Rc : creg c := creg_eval _ _ _ G.
Let Rb : creg cb := creg_eval _ _ _ G.

Let Rt k x : creg (ctube t rho delta k x).
Proof. apply creg_eval, cereg_shift, G. Qed.

Let HBs k sigma : s1per (comp_shift (dcomp k sigma) cb) (comp_shift k (comp_shift sigma cb)).
Proof.
  exact (s1per_ext _ _ (HB _) _ _ (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rb))).
Qed.

Lemma s1_rel_refl sigma : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  s1per (comp_shift sigma c) (comp_shift sigma cb).
Proof.
  intros E; apply (s1per_glue _ _ (HB sigma) (creg_shift _ _ Rb) (proj1 (creg_shift _ _ Rb)) _
    (creg_shift _ _ Rc)).
  intros k; exists (comp_shift (dcomp k sigma) cb); split; [apply HBs |].
  apply (c0cof_agree _ _ _ (creg_shift _ _ Rc)), (c0cof_shift2 _ _ _ _ Rc).
  assert (Ek : dsubst (dcomp (dcomp k sigma) delta) r = dsubst (dcomp (dcomp k sigma) delta) r')
    by (rewrite !dsubst_dcomp2, E; reflexivity).
  exact (s1_cof_refl r r' a t b rho delta G _ Ek).
Qed.

Lemma s1_rel_tube sigma : Semantics.sat (dcomp sigma delta) a ->
  s1per (comp_shift sigma c) (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')).
Proof.
  intros Ha; apply (s1per_glue _ _ (HT sigma _ Ha) (Rt _ _) (proj1 (Rt _ _)) _ (creg_shift _ _ Rc)).
  intros k.
  assert (Hk : Semantics.sat (dcomp (dcomp k sigma) delta) a)
    by (apply (sat_ext _ _ _ (seq_sym _ _ (dcomp_assoc _ _ _))), sat_mono, Ha).
  assert (Ek : dsubst k (dsubst (dcomp sigma delta) r') = dsubst (dcomp (dcomp k sigma) delta) r')
    by (symmetry; apply dsubst_dcomp2).
  pose proof (comp_eq_sym _ _ (ctube_shift t rho delta G k sigma (dsubst (dcomp sigma delta) r'))) as Ct.
  rewrite Ek in Ct.
  destruct (stage_cases r r' a (dcomp (dcomp k sigma) delta)) as [E | [(E & _) | (_ & Ha')]];
    [| | contradiction].
  - exists (comp_shift (dcomp k sigma) cb); split.
    + apply (fun H => s1per_ext _ _ H _ _ (comp_eq_refl _) Ct); rewrite <- E; apply s1per_sym, HTB, Hk.
    + apply (c0cof_agree _ _ _ (creg_shift _ _ Rc)), (c0cof_shift2 _ _ _ _ Rc),
        (s1_cof_refl r r' a t b rho delta G _ E).
  - exists (ctube t rho delta (dcomp k sigma) (dsubst (dcomp (dcomp k sigma) delta) r')); split.
    + exact (s1per_ext _ _ (HT _ _ Hk) _ _ (comp_eq_refl _) Ct).
    + apply (c0cof_agree _ _ _ (creg_shift _ _ Rc)), (c0cof_shift2 _ _ _ _ Rc),
        (s1_cof_tube r r' a t b rho delta G _ E Hk).
Qed.

(** Off a trivial direction and the cofibration, the composition is
    coherent: at each later stage it is related to what it is there,
    through its base, its tube or the stuck composition at that stage. *)
Lemma s1_coh sigma : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  (forall d d', s1coh (comp_shift sigma c) (dsubst (dcomp sigma delta) r)
     (dsubst (dcomp sigma delta) r') (csubst (dcomp sigma delta) a) d d' -> s1per d d') /\
  s1stuck (comp_shift sigma c) (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a).
Proof.
  intros Er Ea.
  pose proof (fun s => comp_eq_sym _ _ (comp_eq_shift_comp s sigma c Rc)) as Cs.
  assert (Ers : forall s, dsubst s (dsubst (dcomp sigma delta) r) <> dsubst s (dsubst (dcomp sigma delta) r') ->
                dsubst (dcomp (dcomp s sigma) delta) r <> dsubst (dcomp (dcomp s sigma) delta) r')
    by (intros s; rewrite !dsubst_dcomp2; exact (fun H => H)).
  assert (Eas : forall s, ~ Semantics.sat s (csubst (dcomp sigma delta) a) ->
                ~ Semantics.sat (dcomp (dcomp s sigma) delta) a)
    by (intros s; rewrite sat_csubst_dcomp; exact (fun H => H)).
  assert (Sat2 : forall s s', Semantics.sat s' (csubst s (csubst (dcomp sigma delta) a)) ->
                 Semantics.sat (dcomp (dcomp s' (dcomp s sigma)) delta) a).
  { intros s s' H; rewrite Semantics.sat_csubst, sat_csubst_dcomp in H.
    refine (proj1 (sat_ext _ _ _ _) H); intros n; unfold dcomp; destruct (delta n); cbn;
      rewrite ?dsubst_comp; reflexivity. }
  assert (Ct : forall s1 s2 x, seq s1 s2 -> comp_eq (ctube t rho delta s1 x) (ctube t rho delta s2 x))
    by (intros s1 s2 x Q m s0; apply rrel_req, (ctube_seq _ _ _ _ _ _ m G Q s0 s0 (seq_refl _))).
  assert (Cb : forall s1 s2, seq s1 s2 -> comp_eq (comp_shift s1 cb) (comp_shift s2 cb))
    by (intros s1 s2; apply comp_eq_shift_seq, Rb).
  pose proof (proj1 (creg_shift sigma _ Rc)) as Mc.
  pose proof (cmono_tube_base _ Mc) as (MT & MB).
  split.
  - intros d d' K; destruct K as [s E | s E Hs | s s' x E Hs Hs' | s s' E Hs].
    + assert (Ek : dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r')
        by (rewrite !dsubst_dcomp2; exact E).
      apply (s1per_ext _ _ (s1per_move _ _ _ _ (proj1 (creg_shift _ _ Rc)) (cmono_shift _ _ MB)
               (c1cof_comp_eq _ _ (comp_eq_refl _))
               (c1cof_sym _ _ (s1_c1_hbase r r' a t b rho delta G _ Er Ea s))
               (s1_rel_refl _ Ek)) _ _ (Cs s) (comp_eq_refl _)).
    + pose proof (s1_rel_tube _ (proj1 (sat_csubst_dcomp _ _ _ _) Hs)) as D.
      rewrite dsubst_dcomp2 in D.
      exact (s1per_ext _ _ (s1per_move _ _ _ _ (proj1 (creg_shift _ _ Rc)) (cmono_shift _ _ MT)
               (c1cof_comp_eq _ _ (comp_eq_refl _))
               (c1cof_sym _ _ (s1_c1_htube r r' a t b rho delta G _ Er Ea s _)) D)
               _ _ (Cs s) (comp_eq_refl _)).
    + pose proof (s1_c1_htube r r' a t b rho delta G _ (Ers s E) (Eas s Hs) s' x) as T1.
      pose proof (s1_c1_htube r r' a t b rho delta G _ Er Ea (dcomp s' s) x) as T2.
      pose proof (s1per_ext _ _ (HT _ x (Sat2 s s' Hs')) _ _ (comp_eq_refl _)
                    (Ct _ _ x (seq_sym _ _ (dcomp_assoc s' s sigma)))) as H0.
      refine (s1per_ext _ _ (s1per_move _ _ _ _ _ (cmono_shift _ _ MT) (c1cof_sym _ _ T1)
                (c1cof_sym _ _ T2) H0) _ _ _ (comp_eq_refl _)).
      * apply cmono_shift, (cmono_tube_base _ (proj1 (creg_shift _ _ Rc))).
      * apply comp_eq_shift, chtube_ext, (Cs s).
    + pose proof (s1_c1_hbase r r' a t b rho delta G _ (Ers s E) (Eas s Hs) s') as B1.
      pose proof (s1_c1_hbase r r' a t b rho delta G _ Er Ea (dcomp s' s)) as B2.
      pose proof (s1per_ext _ _ (HB (dcomp s' (dcomp s sigma))) _ _ (comp_eq_refl _)
                    (Cb _ _ (seq_sym _ _ (dcomp_assoc s' s sigma)))) as H0.
      refine (s1per_ext _ _ (s1per_move _ _ _ _ _ (cmono_shift _ _ MB) (c1cof_sym _ _ B1)
                (c1cof_sym _ _ B2) H0) _ _ _ (comp_eq_refl _)).
      * apply cmono_shift, (cmono_tube_base _ (proj1 (creg_shift _ _ Rc))).
      * apply comp_eq_shift, chbase_ext, (Cs s).
  - intros s E Hs; exists (csubst (dcomp (dcomp s sigma) delta) a); split.
    + pose proof (s1_chcom r r' a t b rho delta _ (Ers s E) (Eas s Hs)) as H; rewrite !dsubst_dcomp2 in H.
      exact (chcom_ext _ _ _ _ _ (Cs s) H).
    + intros s'; rewrite !Semantics.sat_csubst; apply sat_ext; intros n; unfold dcomp;
        destruct (delta n); cbn; rewrite ?dsubst_comp; reflexivity.
Qed.

End Coherent.

End OneSide.
