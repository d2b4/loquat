(** The end at the target of C4's filler of a stuck composition in the
    circle, as [s1ind_comt] reads it (NbeFillS1.v): there the filler is
    the composition of the scrutinee's tube, read as a path, and base,
    and it is related to the scrutinee at every stage. Along a trivial
    direction both are the base, where the cofibration holds both are
    the tube at the target, and elsewhere both are stuck compositions
    whose tubes and bases are the scrutinee's, at the stages after it.

    Source: Written here, following C3's NbeFillS1End.v
    (CartesianCircle), unchanged but for C4's names (part (n3d8d4b4a)
    of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFillS1, CartesianUniverses.NbeKanS1,
    CartesianUniverses.NbeS1Agree, CartesianUniverses.NbeS1Laws,
    CartesianUniverses.NbeKanS1Read, CartesianUniverses.NbeKanS1Coh,
    CartesianUniverses.NbeCofS1, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeExtReadings, CartesianUniverses.NbeSbS1,
    CartesianUniverses.NbeSemS1, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeSlotCof,
    CartesianUniverses.NbeNeApp, CartesianUniverses.ComLaws,
    CartesianInterval.Semantics, CartesianInterval.StageCases.

    License: MIT. *)

From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianInterval Require Import StageCases.
From Loquat.CartesianUniverses Require Export NbeFillS1.
From Loquat.CartesianUniverses Require Import NbeKanS1 NbeS1Agree NbeS1Laws NbeKanS1Read NbeKanS1Coh NbeCofS1 NbeSubstWk NbeExtReadings
  NbeSbS1 NbeSemS1 NbeKanFill NbeRegular NbeSlotCof NbeNeApp ComLaws.

Section End.

Variables (X wb wl : comp) (rho : cenv) (r r' : dim) (a : cof).
Hypotheses (G : cereg rho) (RX : creg X) (Rb : creg wb) (Rl : creg wl)
  (SX : forall s, s1per (comp_shift s X) (comp_shift s X)) (H : chcom X r r' a).

Local Notation env := (cs1env X wb wl rho).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation c := (ceval (com TS1 r r' a tube (var 0)) env dvar).
Local Notation cb := (ceval (var 0) env dvar).

Let E : cereg env.
Proof. apply cereg_cs1env; assumption. Qed.

Let S0 : s1per X X.
Proof. exact (s1per_ext _ _ (SX dvar) _ _ (comp_eq_shift_dvar X RX) (comp_eq_shift_dvar X RX)). Qed.

Let Rt := proj1 (creg_tube_base _ RX).
Let Ru := proj2 (creg_tube_base _ RX).
Let Rc := creg_eval (com TS1 r r' a tube (var 0)) env dvar E.

(** The scrutinee's tube and base related to themselves. *)
Let Inv : (forall sigma z, Semantics.sat sigma a ->
     s1per (comp_shift (dscons z sigma) (chtube X)) (comp_shift (dscons z sigma) (chtube X))) /\
  (forall sigma, s1per (comp_shift sigma (chbase X)) (comp_shift sigma (chbase X))).
Proof.
  destruct (s1per_hcom_inv2 _ _ _ _ _ _ S0 H H) as (_ & Ht & Hb & _); auto.
Qed.

(** The hypotheses of the composition's coherence (NbeKanS1Coh.v). *)
Let P0 : s1parts X r a (chtube X) (chbase X) a := s1parts_s1per _ _ _ _ _ _ S0 H H.
Let RT0 := proj1 (creg_tube_base _ RX).
Let RB0 := proj2 (creg_tube_base _ RX).

Let HB k : s1per (comp_shift k cb) (comp_shift k cb).
Proof.
  pose proof (fill_s1_base X wb wl _ _ wb wl rho rho r a a G G RX RT0 RB0 Rb Rb Rl Rl P0) as P.
  exact (proj2 (proj2 (proj1 (cper_s1_iff _ _ _ _ E) P)) k).
Qed.

Let HT k x : Semantics.sat (dcomp k dvar) a ->
  s1per (ctube tube env dvar k x) (ctube tube env dvar k x).
Proof.
  intros Ha; exact (cper_s1_s1per _ _ _ _ (cereg_shift _ _ E)
    (fill_s1_tube X wb wl _ _ wb wl rho rho r a a G G RX RT0 RB0 Rb Rb Rl Rl P0 k x Ha)).
Qed.

Let HTB k : Semantics.sat (dcomp k dvar) a ->
  s1per (ctube tube env dvar k (dsubst (dcomp k dvar) r)) (comp_shift k cb).
Proof.
  intros Ha; exact (cper_s1_s1per _ _ _ _ (cereg_shift _ _ E) (fill_s1_tube_base X wb wl _ _ rho r a a G RX Rb Rl P0 k Ha)).
Qed.

Let XT s x : c1cof (ctube tube env dvar s x) (comp_shift (dscons x s) (chtube X)).
Proof. apply ccof_c1cof, ccof_tube_cs1envp; assumption. Qed.

Let XB s : c1cof (comp_shift s cb) (comp_shift s (chbase X)).
Proof. apply ccof_c1cof, ccof_shift, ccof_var, E. Qed.

Let Mt s x : cmono (ctube tube env dvar s x).
Proof. apply creg_eval, cereg_shift, E. Qed.

(** The composition and the scrutinee at every stage. *)
Lemma fill_s1_end_com s : s1per (comp_shift s c) (comp_shift s X).
Proof.
  destruct (s1per_hcom_inv2 _ _ _ _ _ _ S0 H H) as (_ & _ & _ & _ & _ & K & U & _).
  destruct (stage_cases r r' a (dcomp s dvar)) as [Er | [(Er & Ha) | (Er & Ha)]].
  - pose proof (s1_rel_refl r r' a tube (var 0) env dvar E HB s Er) as P.
    pose proof (K _ _ (s1coh_diag X r r' a s Er)) as Q.
    refine (s1per_trans _ _ _ (s1per_move _ _ _ _ _ _ (c1cof_comp_eq _ _ (comp_eq_refl _)) (XB s) P)
      (s1per_sym _ _ Q)).
    + apply cmono_shift, Rc.
    + apply cmono_shift, Ru.
  - pose proof (s1_rel_tube r r' a tube (var 0) env dvar E HT HTB s Ha) as P.
    pose proof (K _ _ (s1coh_tube X r r' a s Er Ha)) as Q.
    refine (s1per_trans _ _ _ (s1per_move _ _ _ _ _ _ (c1cof_comp_eq _ _ (comp_eq_refl _)) (XT _ _) P)
      (s1per_sym _ _ Q)).
    + apply cmono_shift, Rc.
    + apply cmono_shift, Rt.
  - destruct (U s Er Ha) as (a1 & H1 & Ea1).
    destruct (s1per_hcom_inv2 _ _ _ _ _ _ (SX s) H1 H1) as (_ & _ & _ & _ & _ & K1 & U1 & _).
    destruct (s1_coh r r' a tube (var 0) env dvar E HB HT HTB s Er Ha) as (Kc & Uc).
    destruct Inv as (Ct & Cb).
    pose proof (cmono_tube_base _ (cmono_shift s _ (proj1 Rc))) as (MT & MB).
    pose proof (cmono_tube_base _ (cmono_shift s _ (proj1 RX))) as (MT1 & MB1).
    assert (Hs : forall q, Semantics.sat q (csubst s a) -> Semantics.sat (dcomp q s) a)
      by (intros q Hq; apply (proj1 (Semantics.sat_csubst_dcomp a dvar s q)), Hq).
    apply (s1per_hcom _ _ (dsubst s r) (dsubst s r') (csubst s a) a1);
      [ | | | | | | | exact Kc | exact Uc | exact K1 | exact U1].
    + exact (s1_chcom r r' a tube (var 0) env dvar s Er Ha).
    + exact H1.
    + intros q; symmetry; apply Ea1.
    + intros q x Hq.
      pose proof (Ct (dcomp q s) x (Hs q Hq)) as T0.
      pose proof (K _ _ (s1coh_htube X r r' a s q x Er Ha Hq)) as Q.
      refine (s1per_trans _ _ _ _ (s1per_sym _ _ Q)).
      refine (s1per_move _ _ _ _ (cmono_shift _ _ MT) (proj1 (creg_shift _ _ Rt)) _
        (c1cof_comp_eq _ _ (comp_eq_refl _)) T0).
      exact (c1cof_trans _ _ _ (c1cof_sym _ _ (XT (dcomp q s) x))
        (c1cof_sym _ _ (s1_c1_htube r r' a tube (var 0) env dvar E s Er Ha q x))).
    + intros q.
      pose proof (K _ _ (s1coh_hbase X r r' a s q Er Ha)) as Q.
      refine (s1per_trans _ _ _ _ (s1per_sym _ _ Q)).
      refine (s1per_move _ _ _ _ (cmono_shift _ _ MB) (proj1 (creg_shift _ _ Ru)) _
        (c1cof_comp_eq _ _ (comp_eq_refl _)) (Cb (dcomp q s))).
      exact (c1cof_trans _ _ _ (c1cof_sym _ _ (XB (dcomp q s)))
        (c1cof_sym _ _ (s1_c1_hbase r r' a tube (var 0) env dvar E s Er Ha q))).
    + intros q Hq; pose proof (HTB (dcomp q s) (Hs q Hq)) as P; rewrite dsubst_dcomp2 in P.
      exact (s1per_move _ _ _ _ (cmono_shift _ _ MT) (cmono_shift _ _ MB)
        (c1cof_sym _ _ (s1_c1_htube r r' a tube (var 0) env dvar E s Er Ha q _))
        (c1cof_sym _ _ (s1_c1_hbase r r' a tube (var 0) env dvar E s Er Ha q)) P).
    + exact (proj1 (proj2 (proj2 (proj2 (s1per_hcom_inv2 _ _ _ _ _ _ (SX s) H1 H1))))).
Qed.

(** * The filler at the target *)

Local Notation F := (fill TS1 r a tube (var 0)).

(** At the stage [σ] and the point [r'] of its line, the filler is
    related to the scrutinee. *)
Theorem fill_s1_end sigma :
  let D := dscons (dsubst (dcomp sigma dvar) r') (dcomp sigma dvar) in
  cper TS1 (cenv_shift sigma env) D (ceval F (cenv_shift sigma env) D) (comp_shift sigma X).
Proof.
  intros D.
  assert (Es : cereg (cenv_shift sigma env)) by (apply cereg_shift, E).
  rewrite <- (cper_l_dsubst TS1 (cenv_shift sigma env) D (comp_shift sigma X) F (dscons r' dvar)
    (cenv_shift sigma env) (dcomp sigma dvar) D Es Es (creg_shift _ _ RX)) by (intros [| n]; reflexivity).
  change (tm_dsubst (dscons r' dvar) F) with (tm_dsubst1 r' F); rewrite fill_dsubst1.
  apply (cper_l_eq _ _ _ (comp_shift sigma c)); [exact Es | apply creg_eval, Es | apply comp_eq_shift_eval, E |].
  apply (proj2 (cper_s1_iff _ _ _ _ Es)); split; [apply creg_shift, Rc | split; [apply creg_shift, RX |]]; intros s.
  exact (s1per_ext _ _ (fill_s1_end_com (dcomp s sigma)) _ _ (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rc))
    (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ RX))).
Qed.

End End.
