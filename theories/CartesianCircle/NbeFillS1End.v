(** The end at the target of C3's filler of a stuck composition in the
    circle, as [s1ind_comt] reads it (NbeFillS1.v): there the filler is
    the composition of the scrutinee's tube, read as a path, and base,
    and it is related to the scrutinee at every stage. Along a trivial
    direction both are the base, where the cofibration holds both are
    the tube at the target, and elsewhere both are stuck compositions
    whose tubes and bases are the scrutinee's, at the stages after it.

    Source: Written here, after C3's NbeKanS1.v, whose [s1_com_rel]
    relates two compositions at the circle by the same cases on the
    stage; one side here is the scrutinee, whose coherence ([s1coh],
    [s1stuck], NbePerS1.v) relates it to its tube and base at the later
    stages, as the composition's coherence does it (NbeKanS1Coh.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeFillS1, CartesianCircle.NbeKanS1,
    CartesianCircle.NbeS1Agree, CartesianCircle.NbeS1Order,
    CartesianCircle.NbeKanFill, CartesianCircle.Induction,
    CartesianInterval.Semantics.

    License: MIT. *)

From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require Export NbeFillS1.
From Loquat.CartesianCircle Require Import NbeKanS1 NbeS1Agree NbeS1Order NbeKanFill Induction.

Lemma ccof_c1cof c d : ccof c d -> c1cof c d.
Proof.
  intros (L & U); split; intros m sigma;
    [destruct (L m) as (m' & V) | destruct (U m) as (m' & V)]; exists m'; apply V.
Qed.

Lemma c1cof_trans c d e : c1cof c d -> c1cof d e -> c1cof c e.
Proof.
  intros (L1 & U1) (L2 & U2); split; intros m sigma;
    [destruct (L1 m sigma) as (m1 & V1); destruct (L2 m1 sigma) as (m2 & V2)
    | destruct (U2 m sigma) as (m1 & V1); destruct (U1 m1 sigma) as (m2 & V2)];
    exists m2; eapply rle_trans; eassumption.
Qed.

(** A stuck composition related by [cs1] is coherent. *)
Lemma cs1_coh_inv x y r r' a : cs1 x y -> chcom x r r' a ->
  (forall d d', s1coh x r r' a d d' -> cs1 d d') /\ s1stuck x r r' a.
Proof.
  intros S H; destruct S as [x y t Hx _ _ _ | x y r1 r1' a0 a1 Hx _ _ _ _ _ _ K U _ _];
    [destruct (crnf_chcom _ _ _ _ _ Hx H) |].
  destruct (chcom_unique _ _ _ _ _ _ _ Hx H) as (-> & -> & ->); split; assumption.
Qed.

Section End.

Variables (X wb wl : comp) (rho : cenv) (r r' : dim) (a : cof).
Hypotheses (G : cereg rho) (RX : creg X) (Rb : creg wb) (Rl : creg wl)
  (SX : forall s, cs1 (comp_shift s X) (comp_shift s X)) (H : chcom X r r' a).

Local Notation env := (cs1env X wb wl rho).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation c := (ceval (com TS1 r r' a tube (var 0)) env dvar).
Local Notation cb := (ceval (var 0) env dvar).

Let E : cereg env.
Proof. apply cereg_cs1env; assumption. Qed.

Let S0 : cs1 X X.
Proof. exact (cs1_comp_eq _ _ _ _ (comp_eq_shift_id _ RX) (comp_eq_shift_id _ RX) (SX dvar)). Qed.

Let Rt := proj1 (creg_tube_base _ RX).
Let Ru := proj2 (creg_tube_base _ RX).
Let Rc := creg_eval (com TS1 r r' a tube (var 0)) env dvar E.

(** The scrutinee's tube and base related to themselves. *)
Let Inv : (forall sigma z, Semantics.sat sigma a ->
     cs1 (comp_shift (dscons z sigma) (chtube X)) (comp_shift (dscons z sigma) (chtube X))) /\
  (forall sigma, cs1 (comp_shift sigma (chbase X)) (comp_shift sigma (chbase X))).
Proof.
  destruct (cs1_hcom_inv _ _ _ _ _ S0 H) as (a0 & H0 & _ & Ht & Hb & _).
  destruct (chcom_unique _ _ _ _ _ _ _ H H0) as (_ & _ & <-); auto.
Qed.

(** The hypotheses of the composition's coherence (NbeKanS1Coh.v). *)
Let HB k : cs1 (comp_shift k cb) (comp_shift k cb).
Proof. exact (proj2 (proj2 (fill_s1_base X X wb wb wl wl rho rho r r' a a G G RX RX Rb Rb Rl Rl S0 H H)) k). Qed.

Let HT k x : Semantics.sat (dcomp k dvar) a ->
  cs1 (ctube tube env dvar k x) (ctube tube env dvar k x).
Proof.
  intros Ha; exact (cper_s1_cs1 _ _ _ _
    (fill_s1_tube X X wb wb wl wl rho rho r r' a a G G RX RX Rb Rb Rl Rl S0 H H k x Ha)).
Qed.

Let HTB k : Semantics.sat (dcomp k dvar) a ->
  cs1 (ctube tube env dvar k (dsubst (dcomp k dvar) r)) (comp_shift k cb).
Proof.
  intros Ha; exact (cper_s1_cs1 _ _ _ _ (fill_s1_tube_base X X wb wl rho r r' a a G RX Rb Rl S0 H H k Ha)).
Qed.

Let XT s x : c1cof (ctube tube env dvar s x) (comp_shift (dscons x s) (chtube X)).
Proof. apply ccof_c1cof, ccof_tube_cs1env; assumption. Qed.

Let XB s : c1cof (comp_shift s cb) (comp_shift s (chbase X)).
Proof. apply ccof_c1cof, ccof_shift, ccof_var, E. Qed.

Let Mt s x : cmono (ctube tube env dvar s x).
Proof. apply creg_eval, cereg_shift, E. Qed.

(** The composition and the scrutinee at every stage. *)
Lemma fill_s1_end_com s : cs1 (comp_shift s c) (comp_shift s X).
Proof.
  destruct (cs1_coh_inv _ _ _ _ _ S0 H) as (K & U).
  destruct (stage_cases r r' a (dcomp s dvar)) as [Er | [(Er & Ha) | (Er & Ha)]].
  - pose proof (s1_rel_refl r r' a tube (var 0) env dvar E HB s Er) as P.
    pose proof (K _ _ (s1coh_diag X r r' a s Er)) as Q.
    refine (cs1_trans _ _ _ (cs1_move _ _ _ _ _ _ (c1cof_comp_eq _ _ (comp_eq_refl _)) (XB s) P)
      (cs1_sym _ _ Q)).
    + apply cmono_shift, Rc.
    + apply cmono_shift, Ru.
  - pose proof (s1_rel_tube r r' a tube (var 0) env dvar E HT HTB s Ha) as P.
    pose proof (K _ _ (s1coh_tube X r r' a s Er Ha)) as Q.
    refine (cs1_trans _ _ _ (cs1_move _ _ _ _ _ _ (c1cof_comp_eq _ _ (comp_eq_refl _)) (XT _ _) P)
      (cs1_sym _ _ Q)).
    + apply cmono_shift, Rc.
    + apply cmono_shift, Rt.
  - destruct (U s Er Ha) as (a1 & H1 & Ea1).
    destruct (cs1_coh_inv _ _ _ _ _ (SX s) H1) as (K1 & U1).
    destruct (s1_coh r r' a tube (var 0) env dvar E HB HT HTB s Er Ha) as (Kc & Uc).
    destruct Inv as (Ct & Cb).
    pose proof (cmono_tube_base _ (cmono_shift s _ (proj1 Rc))) as (MT & MB).
    pose proof (cmono_tube_base _ (cmono_shift s _ (proj1 RX))) as (MT1 & MB1).
    assert (Hs : forall q, Semantics.sat q (csubst s a) -> Semantics.sat (dcomp q s) a)
      by (intros q Hq; apply (proj1 (Semantics.sat_csubst_dcomp a dvar s q)), Hq).
    apply (cs1_hcom _ _ (dsubst s r) (dsubst s r') (csubst s a) a1);
      [ | | | | | | | exact Kc | exact Uc | exact K1 | exact U1].
    + exact (s1_chcom r r' a tube (var 0) env dvar s Er Ha).
    + exact H1.
    + intros q; symmetry; apply Ea1.
    + intros q x Hq.
      pose proof (Ct (dcomp q s) x (Hs q Hq)) as T0.
      pose proof (K _ _ (s1coh_htube X r r' a s q x Er Ha Hq)) as Q.
      refine (cs1_trans _ _ _ _ (cs1_sym _ _ Q)).
      refine (cs1_move _ _ _ _ (cmono_shift _ _ MT) (proj1 (creg_shift _ _ Rt)) _
        (c1cof_comp_eq _ _ (comp_eq_refl _)) T0).
      exact (c1cof_trans _ _ _ (c1cof_sym _ _ (XT (dcomp q s) x))
        (c1cof_sym _ _ (s1_c1_htube r r' a tube (var 0) env dvar E s Er Ha q x))).
    + intros q.
      pose proof (K _ _ (s1coh_hbase X r r' a s q Er Ha)) as Q.
      refine (cs1_trans _ _ _ _ (cs1_sym _ _ Q)).
      refine (cs1_move _ _ _ _ (cmono_shift _ _ MB) (proj1 (creg_shift _ _ Ru)) _
        (c1cof_comp_eq _ _ (comp_eq_refl _)) (Cb (dcomp q s))).
      exact (c1cof_trans _ _ _ (c1cof_sym _ _ (XB (dcomp q s)))
        (c1cof_sym _ _ (s1_c1_hbase r r' a tube (var 0) env dvar E s Er Ha q))).
    + intros q Hq; pose proof (HTB (dcomp q s) (Hs q Hq)) as P; rewrite dsubst_dcomp2 in P.
      exact (cs1_move _ _ _ _ (cmono_shift _ _ MT) (cmono_shift _ _ MB)
        (c1cof_sym _ _ (s1_c1_htube r r' a tube (var 0) env dvar E s Er Ha q _))
        (c1cof_sym _ _ (s1_c1_hbase r r' a tube (var 0) env dvar E s Er Ha q)) P).
    + destruct (cs1_hcom_inv _ _ _ _ _ (SX s) H1) as (a2 & H2 & _ & _ & _ & Htb2).
      destruct (chcom_unique _ _ _ _ _ _ _ H1 H2) as (_ & _ & <-); exact Htb2.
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
  apply (cper_l_eq _ _ _ (comp_shift sigma c)); [exact Es | apply creg_eval, Es | apply comp_eq_eval_shift, E |].
  split; [apply creg_shift, Rc | split; [apply creg_shift, RX |]]; intros s.
  exact (cs1_comp_eq _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rc))
    (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ RX)) (fill_s1_end_com (dcomp s sigma))).
Qed.

End End.
