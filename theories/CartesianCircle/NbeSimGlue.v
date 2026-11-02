(** The case of Glue types in the invariance of C3's relations under
    similarity (NbeSim.v): the statements [cper_sim_at] and
    [cteq_sim_at] of the theorem, at one type, and their proof at a
    Glue type from those at its parts [T] and [B]. Similar Glue closures
    have cofibrations that hold at the same later stages, so both sides
    take the same branch, and every clause off the cofibration moves
    along similar [unglue]s of the same computations (NbeSimClo.v); the
    readbacks of similar equivalences at similar [equiv T B] are equal
    (EvalSimilar.v's [eval_sim]).

    Source: Written here, following C2's NbeSimGlue.v (CartesianGlue),
    unchanged but for the circle among the types, and through it C1c's
    NbeSim.v (CartesianPiSigma), whose statements and helpers C2's
    states for its terms, with the clauses
    of Glue types of NbePer.v; split from NbeSim.v for the line
    guideline, as NbePerLawsGlue.v is from NbePerLaws.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSimNe, CartesianCircle.Equivalences,
    CartesianCircle.ComGlueLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NbeSimNe.
From Loquat.CartesianCircle Require Import Equivalences ComGlueLaws.

Import ListNotations.

(** * The statements *)

Definition cper_sim_at (A' : ty) : Prop := forall A rho delta rho' delta' c c' d d',
  cereg rho -> cereg rho' -> cclo_sim A rho delta A' rho' delta' ->
  creg c -> creg c' -> creg d -> creg d' -> csim c d -> csim c' d' ->
  cper A rho delta c c' <-> cper A' rho' delta' d d'.

Definition cteq_sim_at (A' : ty) : Prop :=
  forall A rho1 delta1 rho1' delta1' B rho2 delta2 B' rho2' delta2',
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cclo_sim A rho1 delta1 A' rho1' delta1' -> cclo_sim B rho2 delta2 B' rho2' delta2' ->
  cteq A rho1 delta1 B rho2 delta2 <-> cteq A' rho1' delta1' B' rho2' delta2'.

Lemma and3_iff (a b a' b' P P' : Prop) :
  a -> b -> a' -> b' -> (P <-> P') -> (a /\ b /\ P <-> a' /\ b' /\ P').
Proof. tauto. Qed.

Lemma and_iff (P P' Q Q' : Prop) : (P <-> P') -> (Q <-> Q') -> (P /\ Q <-> P' /\ Q').
Proof. tauto. Qed.

Lemma imp_iff (P P' Q Q' : Prop) : (P <-> P') -> (Q <-> Q') -> ((P -> Q) <-> (P' -> Q')).
Proof. tauto. Qed.

Lemma imp2_iff (a b P P' : Prop) : (a -> b -> (P <-> P')) -> ((a -> b -> P) <-> (a -> b -> P')).
Proof. tauto. Qed.

Lemma all_iff {X : Type} (P P' : X -> Prop) :
  (forall x, P x <-> P' x) -> ((forall x, P x) <-> (forall x, P' x)).
Proof. intros H; split; intros K x; apply H, K. Qed.

Lemma cnf_sim c d sigma t : csim c d -> cnf c sigma t <-> cnf d sigma t.
Proof.
  intros H; split; intros (m & Hm); exists m; intros m' L;
    [rewrite <- (rnfo_sim _ _ (H m' sigma)) | rewrite (rnfo_sim _ _ (H m' sigma))]; auto.
Qed.

Lemma rnfs_sim a b : rsim a b -> rnfs a <-> rnfs b.
Proof.
  intros H; destruct a, b; simpl in H; try contradiction; try discriminate;
    split; intros X; destruct X as [X | (t' & X)]; try discriminate;
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

(** Kripke closures of regular environments are regular. *)
Lemma cereg_kripke xi sigma rho : cereg rho -> cereg (cenv_ren xi (cenv_shift sigma rho)).
Proof. intros G; apply cereg_ren, cereg_shift, G. Qed.

(** * Glue types *)

(** Similar [unglue]s of the same computations relate alike. *)
Lemma cper_sim_unglue B' a1 T1 f1 B1 rho1 delta1 a1' T1' f1' B1' rho1' delta1'
  a2 T2 f2 B2 rho2 delta2 a2' T2' f2' B2' rho2' delta2' B rho delta rho' delta' c c' :
  cper_sim_at B' -> cereg rho -> cereg rho' -> cclo_sim B rho delta B' rho' delta' ->
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cclo_sim (TGlue a1 T1 f1 B1) rho1 delta1 (TGlue a1' T1' f1' B1') rho1' delta1' ->
  cclo_sim (TGlue a2 T2 f2 B2) rho2 delta2 (TGlue a2' T2' f2' B2') rho2' delta2' ->
  creg c -> creg c' ->
  cper B rho delta (cunglue a1 rho1 delta1 (ceval f1 rho1 delta1) c)
    (cunglue a2 rho2 delta2 (ceval f2 rho2 delta2) c') <->
  cper B' rho' delta' (cunglue a1' rho1' delta1' (ceval f1' rho1' delta1') c)
    (cunglue a2' rho2' delta2' (ceval f2' rho2' delta2') c').
Proof.
  intros IH G G' H G1 G1' G2 G2' H1 H2 Rc Rc'; apply IH; auto using creg_unglue, creg_eval;
    (eapply cclo_sim_unglue; [eassumption | apply csim_refl]).
Qed.

(** Similar Glue closures read back their equivalences alike, at their
    [equiv T B]. *)
Lemma cclo_sim_glue_rb a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sim (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> forall t,
  crbe (equiv T B) rho delta (ceval f rho delta) t <->
  crbe (equiv T' B') rho' delta' (ceval f' rho' delta') t.
Proof.
  intros H t. pose proof (cclo_sim_glue_f _ _ _ _ _ _ _ _ _ _ _ _ H) as Hf.
  assert (E : forall m, readback m (equiv T B) (cat rho m) delta (ceval f rho delta m)
                      = readback m (equiv T' B') (cat rho' m) delta' (ceval f' rho' delta' m)).
  { intros m; destruct (H m) as (z & tau & E & S & R); injection E as _ -> _ ->.
    rewrite <- ty_ren_equiv, <- ty_dsubst_equiv.
    exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sim m))))))) _ _ _ _ _ _ _ _ _ R S (Hf m)). }
  unfold crbe; split; intros (m & Hm); exists m; intros m' Le; [rewrite <- E | rewrite E]; apply Hm, Le.
Qed.

Lemma cper_cteq_sim_glue a' T' f' B' :
  cper_sim_at T' -> cteq_sim_at T' -> cper_sim_at B' -> cteq_sim_at B' ->
  cper_sim_at (TGlue a' T' f' B') /\ cteq_sim_at (TGlue a' T' f' B').
Proof.
  intros IHT IHTt IHB IHBt; split.
  - intros A rho delta rho' delta' c c' d d' G G' HC Rc Rc' Rd Rd' Hc Hc'.
    pose proof (cclo_sim_head _ _ _ _ _ _ HC) as Hh.
    destruct A as [| | | | a T f B |]; try (simpl in Hh; contradiction); clear Hh.
    cbn [cper]; apply and3_iff; try assumption.
    destruct (cclo_sim_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ HC) as (D0 & Ds).
    pose proof (cclo_sim_glue_T _ _ _ _ _ _ _ _ _ _ _ _ HC) as HT.
    pose proof (cclo_sim_glue_B _ _ _ _ _ _ _ _ _ _ _ _ HC) as HB.
    rewrite D0; destruct (decide [] (csubst delta' a')); [apply IHT; assumption |].
    assert (E1 : cper B rho delta (cunglue a rho delta (ceval f rho delta) c)
        (cunglue a rho delta (ceval f rho delta) c') <->
      cper B' rho' delta' (cunglue a' rho' delta' (ceval f' rho' delta') d)
        (cunglue a' rho' delta' (ceval f' rho' delta') d'))
      by (apply IHB; auto using creg_unglue, creg_eval; eapply cclo_sim_unglue; eassumption).
    assert (E2 : forall sigma,
      cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c') <->
      cper T' (cenv_shift sigma rho') (dcomp sigma delta') (comp_shift sigma d) (comp_shift sigma d'))
      by (intros sigma; apply IHT; auto using cereg_shift, creg_shift, csim_shift, cclo_sim_shift).
    split; intros (H1 & H2); split; try (apply E1, H1); intros sigma Hs; apply E2, H2;
      [rewrite Ds | rewrite <- Ds]; exact Hs.
  - intros A rho1 delta1 rho1' delta1' Y rho2 delta2 Y' rho2' delta2' G1 G1' G2 G2' HC1 HC2.
    pose proof (cclo_sim_head _ _ _ _ _ _ HC1) as Hh.
    destruct A as [| | | | a T f B0 |]; try (simpl in Hh; contradiction); clear Hh.
    destruct (cclo_sim_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ HC1) as (D0 & Ds).
    pose proof (cclo_sim_glue_T _ _ _ _ _ _ _ _ _ _ _ _ HC1) as HT.
    pose proof (cclo_sim_glue_B _ _ _ _ _ _ _ _ _ _ _ _ HC1) as HB.
    assert (ET : cteq T rho1 delta1 Y rho2 delta2 <-> cteq T' rho1' delta1' Y' rho2' delta2')
      by (apply IHTt; assumption).
    pose proof (cclo_sim_ty_head _ _ _ _ _ _ HC2) as HH.
    cbn [cteq]; rewrite D0.
    destruct (ty_head Y' delta2') as [| | | | a2' T2' f2' B2' |] eqn:E2';
      destruct (ty_head Y delta2) as [| | | | a2 T2 f2 B2 |] eqn:E2;
      try (pose proof (cclo_sim_head _ _ _ _ _ _ HH) as Hh; simpl in Hh; contradiction);
      destruct (decide [] (csubst delta1' a')) eqn:Ed; try exact ET; try tauto.
    (* Both heads are Glue types off their cofibrations. *)
    destruct (cclo_sim_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & D2s).
    pose proof (cclo_sim_glue_T _ _ _ _ _ _ _ _ _ _ _ _ HH) as HT2.
    pose proof (cclo_sim_glue_B _ _ _ _ _ _ _ _ _ _ _ _ HH) as HB2.
    pose proof (fun sigma => proj2 (cclo_sim_glue_dec _ _ _ _ _ _ _ _ _ _ _ _
      (cclo_sim_shift _ _ _ _ _ _ sigma HC1))) as Dss.
    pose proof (fun sigma => cclo_sim_shift _ _ _ _ _ _ sigma HC1) as HC1s.
    pose proof (fun sigma => cclo_sim_shift _ _ _ _ _ _ sigma HH) as HHs.
    pose proof (fun sigma => cclo_sim_shift _ _ _ _ _ _ sigma HB) as HBs.
    pose proof (fun sigma => cereg_shift sigma _ G1) as G1s.
    pose proof (fun sigma => cereg_shift sigma _ G1') as G1s'.
    pose proof (fun sigma => cereg_shift sigma _ G2) as G2s.
    pose proof (fun sigma => cereg_shift sigma _ G2') as G2s'.
    assert (P1 : forall sigma x x', creg x -> creg x' ->
      cper T (cenv_shift sigma rho1) (dcomp sigma delta1) x x' <->
      cper T' (cenv_shift sigma rho1') (dcomp sigma delta1') x x')
      by (intros sigma x x' Rx Rx'; apply IHT; auto using cclo_sim_shift, csim_refl).
    assert (P2 : forall sigma x x', creg x -> creg x' ->
      cper B0 (cenv_shift sigma rho1) (dcomp sigma delta1)
        (capp (cfst (ceval f (cenv_shift sigma rho1) (dcomp sigma delta1))) x)
        (capp (cfst (ceval f2 (cenv_shift sigma rho2) (dcomp sigma delta2))) x') <->
      cper B' (cenv_shift sigma rho1') (dcomp sigma delta1')
        (capp (cfst (ceval f' (cenv_shift sigma rho1') (dcomp sigma delta1'))) x)
        (capp (cfst (ceval f2' (cenv_shift sigma rho2') (dcomp sigma delta2'))) x')).
    { intros sigma x x' Rx Rx'; apply IHB; auto using creg_app, creg_fst, creg_eval;
        (apply csim_capp; [apply csim_fst | apply csim_refl]);
        eapply cclo_sim_glue_f; eauto. }
    apply and_iff; [apply all_iff; intros sigma; rewrite Ds, D2s; reflexivity |].
    apply and_iff; [apply IHBt; assumption |].
    apply and_iff; [apply all_iff; intros sigma; apply IHBt; auto using cclo_sim_shift |].
    apply and_iff; [apply all_iff; intros sigma; apply imp_iff;
      [rewrite Ds; reflexivity | apply IHTt; auto using cclo_sim_shift] |].
    apply and_iff; [apply all_iff; intros sigma; apply all_iff; intros s; apply imp_iff;
      [rewrite Dss; reflexivity | apply IHTt; auto using cereg_shift, cclo_sim_shift] |].
    apply and_iff; [apply all_iff; intros sigma; apply imp_iff; [rewrite Ds; reflexivity |];
      apply all_iff; intros x; apply all_iff; intros x'; split; intros K Hx;
      destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx'); apply P2, K, P1; auto |].
    assert (EQ : ceqv a T f B0 rho1 delta1 T2 f2 B2 rho2 delta2 <->
                 ceqv a' T' f' B' rho1' delta1' T2' f2' B2' rho2' delta2').
    { unfold ceqv; apply all_iff; intros xi; apply all_iff; intros sigma;
        apply imp_iff; [rewrite Ds; reflexivity |].
      pose proof (cclo_sim_glue_rb _ _ _ _ _ _ _ _ _ _ _ _
        (cclo_sim_kripke _ _ _ _ _ _ xi sigma HC1)) as R1.
      pose proof (cclo_sim_glue_rb _ _ _ _ _ _ _ _ _ _ _ _
        (cclo_sim_kripke _ _ _ _ _ _ xi sigma HH)) as R2.
      split; intros (t & H1 & H2); exists t; split;
        first [apply R1; exact H1 | apply R2; exact H2]. }
    (* The interchanges of the [unglue]s, at the closures and at their shifts. *)
    do 2 (apply and_iff; [apply all_iff; intros c; apply all_iff; intros c'; apply imp2_iff;
      intros Rc Rc'; (apply imp_iff; [| apply imp_iff]);
      [eapply cper_sim_unglue; eauto
      | apply all_iff; intros s; apply imp_iff;
        [rewrite Ds; reflexivity | apply IHT; auto using cclo_sim_shift, creg_shift, csim_refl]
      | eapply cper_sim_unglue; eauto] |]).
    apply and_iff; [| apply and_iff; [| exact EQ]];
      apply all_iff; intros sigma; apply all_iff; intros c; apply all_iff; intros c';
      (apply imp_iff; [rewrite Ds; reflexivity |]); apply imp2_iff; intros Rc Rc';
      (apply imp_iff; [| apply imp_iff]).
    all: first [eapply cper_sim_unglue; eauto; fail | apply all_iff; intros s; apply imp_iff;
      [rewrite Dss; reflexivity | apply IHT; auto using cereg_shift, cclo_sim_shift, creg_shift, csim_refl]].
Qed.
