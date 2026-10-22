(** C1c's relations of NbePer.v are invariant under similarity
    (NbeSimClo.v): [cper] relates computations similar to related ones,
    at a closure similar to the original, and [cteq] relates closures
    similar to related ones. The two are proved together, as [cper] at
    [Σ] asks [cteq] of its family.

    Source: Written here, following C1c's NbeCofinal.v, whose
    [cper_cteq_cle] this restates for similarity in place of the
    cofinal order. Abel, Normalization by Evaluation: Dependent Types
    and Impredicativity, habilitation thesis, LMU München, §4.4
    (p. 46), interprets a type by its value in a domain; here closures
    hold syntax, and a renamed type is only similar to the original
    under the environment read through the renaming. The statement is
    an equivalence, since similarity of readings is not symmetric.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeSimClo.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export NbeSimClo.

(** * The theorem *)

Definition cper_sim_at (A' : ty) : Prop := forall A rho delta rho' delta' c c' d d',
  cereg rho -> cereg rho' -> cclo_sim A rho delta A' rho' delta' ->
  creg c -> creg c' -> creg d -> creg d' -> csim c d -> csim c' d' ->
  cper A rho delta c c' <-> cper A' rho' delta' d d'.

Definition cteq_sim_at (A' : ty) : Prop :=
  forall A rho1 delta1 rho1' delta1' B rho2 delta2 B' rho2' delta2',
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cclo_sim A rho1 delta1 A' rho1' delta1' -> cclo_sim B rho2 delta2 B' rho2' delta2' ->
  cteq A rho1 delta1 B rho2 delta2 <-> cteq A' rho1' delta1' B' rho2' delta2'.

Local Lemma and3_iff (a b a' b' P P' : Prop) :
  a -> b -> a' -> b' -> (P <-> P') -> (a /\ b /\ P <-> a' /\ b' /\ P').
Proof. tauto. Qed.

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
Local Lemma cereg_kripke xi sigma rho : cereg rho -> cereg (cenv_ren xi (cenv_shift sigma rho)).
Proof. intros G; apply cereg_ren, cereg_shift, G. Qed.

Theorem cper_cteq_sim A' : cper_sim_at A' /\ cteq_sim_at A'.
Proof.
  induction A' as [| X' IHX Y' IHY | X' IHX Y' IHY | X' IHX a0' a1'];
    try destruct IHX as (IHX & IHXt); try destruct IHY as (IHY & IHYt);
    (split;
    [intros A rho delta rho' delta' c c' d d' G G' HC Rc Rc' Rd Rd' Hc Hc';
     pose proof (cclo_sim_head _ _ _ _ _ _ HC) as Hh;
     destruct A as [| X Y | X Y | X a0 a1]; try (simpl in Hh; contradiction); clear Hh;
     cbn [cper]; apply and3_iff; try assumption
    |intros A rho1 delta1 rho1' delta1' B rho2 delta2 B' rho2' delta2' G1 G1' G2 G2' HC1 HC2;
     pose proof (cclo_sim_head _ _ _ _ _ _ HC1) as Hh1;
     pose proof (cclo_sim_head _ _ _ _ _ _ HC2) as Hh2;
     destruct A as [| X Y | X Y | X a0 a1]; try (simpl in Hh1; contradiction); clear Hh1;
     destruct B' as [| X2' Y2' | X2' Y2' | X2' b0' b1'];
     destruct B as [| X2 Y2 | X2 Y2 | X2 b0 b1]; try (simpl in Hh2; contradiction); clear Hh2;
     cbn [cteq]; try tauto]).
  - (* cper at bool *)
    pose proof (fun sigma t => cnf_sim _ _ sigma t Hc) as E.
    pose proof (fun sigma t => cnf_sim _ _ sigma t Hc') as E'.
    pose proof (fun m sigma => rnfs_sim _ _ (Hc m sigma)) as B.
    pose proof (fun m sigma => rnfs_sim _ _ (Hc' m sigma)) as B'.
    split; intros (S & S' & H); (split; [| split]);
      [exact (cbool_cnf _ _ (fun s t => proj1 (E s t)) (fun s t => proj2 (E s t))
                (fun m s => proj1 (B m s) (proj1 S m s)) S)
      | exact (cbool_cnf _ _ (fun s t => proj1 (E' s t)) (fun s t => proj2 (E' s t))
                (fun m s => proj1 (B' m s) (proj1 S' m s)) S')
      | | exact (cbool_cnf _ _ (fun s t => proj2 (E s t)) (fun s t => proj1 (E s t))
                  (fun m s => proj2 (B m s) (proj1 S m s)) S)
      | exact (cbool_cnf _ _ (fun s t => proj2 (E' s t)) (fun s t => proj1 (E' s t))
                (fun m s => proj2 (B' m s) (proj1 S' m s)) S') |];
      intros sigma; destruct (H sigma) as (t & H1 & H2); exists t;
      rewrite E, E' in *; auto.
  - (* cper at Π *)
    assert (EX : forall xi sigma a a', creg a -> creg a' ->
      cper X (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' <->
      cper X' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') a a')
      by (intros xi sigma a a' Ra Ra'; apply IHX; auto using cereg_kripke, csim_refl;
          exact (cclo_sim_kripke _ _ _ _ _ _ xi sigma (cclo_sim_pi_dom _ _ _ _ _ _ _ _ HC))).
    assert (EY : forall xi sigma a a', creg a -> creg a' ->
      cper Y (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma c')) a') <->
      cper Y' (ccons a (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')
        (capp (cren xi (comp_shift sigma d)) a) (capp (cren xi (comp_shift sigma d')) a')).
    { intros xi sigma a a' Ra Ra'; apply IHY;
        auto using cereg_ccons, cereg_kripke, creg_app, creg_ren, creg_shift, csim_app.
      exact (cclo_sim_pi_cod _ _ _ _ _ _ _ _ a a (cclo_sim_kripke _ _ _ _ _ _ xi sigma HC)
        (csim_refl a)). }
    split; intros H xi sigma a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra');
      apply (EY _ _ _ _ Ra Ra'), H, (EX _ _ _ _ Ra Ra'), Ha.
  - (* cteq at Π *)
    assert (TX : forall xi sigma,
      cteq X (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1)
        X2 (cenv_ren xi (cenv_shift sigma rho2)) (dcomp sigma delta2) <->
      cteq X' (cenv_ren xi (cenv_shift sigma rho1')) (dcomp sigma delta1')
        X2' (cenv_ren xi (cenv_shift sigma rho2')) (dcomp sigma delta2'))
      by (intros xi sigma; apply IHXt; auto using cereg_kripke;
          apply cclo_sim_kripke; eapply cclo_sim_pi_dom; eassumption).
    assert (EX : forall xi sigma a a', creg a -> creg a' ->
      cper X (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) a a' <->
      cper X' (cenv_ren xi (cenv_shift sigma rho1')) (dcomp sigma delta1') a a')
      by (intros xi sigma a a' Ra Ra'; apply IHX; auto using cereg_kripke, csim_refl;
          apply cclo_sim_kripke; eapply cclo_sim_pi_dom; eassumption).
    assert (TY : forall xi sigma a a', creg a -> creg a' ->
      cteq Y (ccons a (cenv_ren xi (cenv_shift sigma rho1))) (dcomp sigma delta1)
        Y2 (ccons a' (cenv_ren xi (cenv_shift sigma rho2))) (dcomp sigma delta2) <->
      cteq Y' (ccons a (cenv_ren xi (cenv_shift sigma rho1'))) (dcomp sigma delta1')
        Y2' (ccons a' (cenv_ren xi (cenv_shift sigma rho2'))) (dcomp sigma delta2'))
      by (intros xi sigma a a' Ra Ra'; apply IHYt; auto using cereg_ccons, cereg_kripke;
          (eapply cclo_sim_pi_cod; [apply cclo_sim_kripke; eassumption | apply csim_refl])).
    split; intros (H1 & H2); split; try (intros xi sigma; apply TX, H1);
      intros xi sigma a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra');
      apply (TY _ _ _ _ Ra Ra'), H2, (EX _ _ _ _ Ra Ra'), Ha.
  - (* cper at Σ *)
    assert (E1 : cper X rho delta (cfst c) (cfst c') <-> cper X' rho' delta' (cfst d) (cfst d'))
      by (apply IHX; auto using creg_fst, csim_fst;
          exact (cclo_sim_sigma_fst _ _ _ _ _ _ _ _ HC)).
    assert (E2 : cper Y (ccons (cfst c) rho) delta (csnd c) (csnd c') <->
      cper Y' (ccons (cfst d) rho') delta' (csnd d) (csnd d'))
      by (apply IHY; auto using cereg_ccons, creg_fst, creg_snd, csim_snd;
          exact (cclo_sim_sigma_snd _ _ _ _ _ _ _ _ _ _ HC (csim_fst _ _ Hc))).
    assert (EX : forall xi sigma a a', creg a -> creg a' ->
      cper X (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' <->
      cper X' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') a a')
      by (intros xi sigma a a' Ra Ra'; apply IHX; auto using cereg_kripke, csim_refl;
          exact (cclo_sim_kripke _ _ _ _ _ _ xi sigma (cclo_sim_sigma_fst _ _ _ _ _ _ _ _ HC))).
    (* The families of neutral readings of similar computations. *)
    assert (EN : forall cc dd xi sigma m A1 B1 rho1 delta1 e A2 B2 rho2 delta2 e2 a a',
      creg cc -> creg dd -> csim cc dd ->
      cc m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
      dd m sigma = RNe (TSigma A2 B2) rho2 delta2 e2 -> creg a -> creg a' ->
      cteq Y (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        B1 (ccons a' (cenv_ren xi (cne_env cc sigma))) delta1 <->
      cteq Y' (ccons a (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')
        B2 (ccons a' (cenv_ren xi (cne_env dd sigma))) delta2).
    { intros cc dd xi sigma m A1 B1 rho1 delta1 e A2 B2 rho2 delta2 e2 a a' Rcc Rdd Hcd E E' Ra Ra'.
      apply IHYt; auto using cereg_ccons, cereg_kripke, cereg_ren, cereg_cne.
      - exact (cclo_sim_sigma_snd _ _ _ _ _ _ _ _ a a (cclo_sim_kripke _ _ _ _ _ _ xi sigma HC)
          (csim_refl a)).
      - exact (cclo_sim_sigma_snd _ _ _ _ _ _ _ _ a' a'
          (cclo_sim_ren _ _ _ _ _ _ xi (cclo_sim_cne _ _ _ _ _ _ _ _ _ _ _ _ Rcc Rdd Hcd E E'))
          (csim_refl a')). }
    split; intros (H1 & H2 & N); (split; [apply E1, H1 | split; [apply E2, H2 |]]).
    + intros dd xi sigma m A2 B2 rho2 delta2 e2 Hdd Hm a a' Ha.
      destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      assert (Hx : exists cc, (cc = c \/ cc = c') /\ csim cc dd /\ creg cc /\ creg dd)
        by (destruct Hdd as [-> | ->]; [exists c | exists c']; auto).
      destruct Hx as (cc & Hcc & Hcd & Rcc & Rdd).
      pose proof (Hcd m sigma) as T; rewrite Hm in T.
      destruct (rsim_ne_inv_r _ _ _ _ _ T) as (A1 & rho1 & delta1 & z & tau & Ecc & -> & _).
      cbn [ty_ren ty_dsubst] in Ecc.
      apply (EN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rcc Rdd Hcd Ecc Hm Ra Ra').
      exact (N cc xi sigma m _ _ _ _ _ Hcc Ecc a a' (proj2 (EX _ _ _ _ Ra Ra') Ha)).
    + intros cc xi sigma m A1 B1 rho1 delta1 e Hcc Hm a a' Ha.
      destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      assert (Hx : exists dd, (dd = d \/ dd = d') /\ csim cc dd /\ creg cc /\ creg dd)
        by (destruct Hcc as [-> | ->]; [exists d | exists d']; auto).
      destruct Hx as (dd & Hdd & Hcd & Rcc & Rdd).
      pose proof (Hcd m sigma) as T; rewrite Hm in T.
      destruct (rsim_ne_inv _ _ _ _ _ T) as (A2 & rho2 & delta2 & z & tau & Edd & EA & _).
      destruct A2 as [| A2 B2 | A2 B2 |]; try discriminate EA.
      apply (EN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rcc Rdd Hcd Hm Edd Ra Ra').
      exact (N dd xi sigma m _ _ _ _ _ Hdd Edd a a' (proj1 (EX _ _ _ _ Ra Ra') Ha)).
  - (* cteq at Σ *)
    assert (T0 : cteq X rho1 delta1 X2 rho2 delta2 <-> cteq X' rho1' delta1' X2' rho2' delta2')
      by (apply IHXt; auto; eapply cclo_sim_sigma_fst; eassumption).
    assert (E0 : forall a a', creg a -> creg a' ->
      cper X rho1 delta1 a a' <-> cper X' rho1' delta1' a a')
      by (intros a a' Ra Ra'; apply IHX; auto using csim_refl;
          eapply cclo_sim_sigma_fst; eassumption).
    assert (T0Y : forall a a', creg a -> creg a' ->
      cteq Y (ccons a rho1) delta1 Y2 (ccons a' rho2) delta2 <->
      cteq Y' (ccons a rho1') delta1' Y2' (ccons a' rho2') delta2')
      by (intros a a' Ra Ra'; apply IHYt; auto using cereg_ccons;
          (eapply cclo_sim_sigma_snd; [eassumption | apply csim_refl])).
    assert (TX : forall xi sigma,
      cteq X (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1)
        X2 (cenv_ren xi (cenv_shift sigma rho2)) (dcomp sigma delta2) <->
      cteq X' (cenv_ren xi (cenv_shift sigma rho1')) (dcomp sigma delta1')
        X2' (cenv_ren xi (cenv_shift sigma rho2')) (dcomp sigma delta2'))
      by (intros xi sigma; apply IHXt; auto using cereg_kripke;
          apply cclo_sim_kripke; eapply cclo_sim_sigma_fst; eassumption).
    assert (EX : forall xi sigma a a', creg a -> creg a' ->
      cper X (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) a a' <->
      cper X' (cenv_ren xi (cenv_shift sigma rho1')) (dcomp sigma delta1') a a')
      by (intros xi sigma a a' Ra Ra'; apply IHX; auto using cereg_kripke, csim_refl;
          apply cclo_sim_kripke; eapply cclo_sim_sigma_fst; eassumption).
    assert (TY : forall xi sigma a a', creg a -> creg a' ->
      cteq Y (ccons a (cenv_ren xi (cenv_shift sigma rho1))) (dcomp sigma delta1)
        Y2 (ccons a' (cenv_ren xi (cenv_shift sigma rho2))) (dcomp sigma delta2) <->
      cteq Y' (ccons a (cenv_ren xi (cenv_shift sigma rho1'))) (dcomp sigma delta1')
        Y2' (ccons a' (cenv_ren xi (cenv_shift sigma rho2'))) (dcomp sigma delta2'))
      by (intros xi sigma a a' Ra Ra'; apply IHYt; auto using cereg_ccons, cereg_kripke;
          (eapply cclo_sim_sigma_snd; [apply cclo_sim_kripke; eassumption | apply csim_refl])).
    split; intros (H0 & H0Y & H1 & H2);
      (split; [apply T0, H0 |]);
      (split; [intros a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra');
               apply (T0Y _ _ Ra Ra'), H0Y, (E0 _ _ Ra Ra'), Ha |]);
      split; try (intros xi sigma; apply TX, H1);
      intros xi sigma a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra');
      apply (TY _ _ _ _ Ra Ra'), H2, (EX _ _ _ _ Ra Ra'), Ha.
  - (* cper at a path type *)
    assert (EL : forall sigma r,
      cper X (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
        (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r) <->
      cper X' (cenv_shift sigma rho') (dscons r (dcomp sigma delta'))
        (cpapp (comp_shift sigma d) r) (cpapp (comp_shift sigma d') r))
      by (intros sigma r; apply IHX;
          auto using cereg_shift, creg_papp, creg_shift, csim_papp_shift;
          exact (cclo_sim_path_line _ _ _ _ _ _ _ _ _ _ r (cclo_sim_shift _ _ _ _ _ _ sigma HC))).
    destruct (cclo_sim_path_ends _ _ _ _ _ _ _ _ _ _ HC) as (S0 & S1).
    assert (EE : forall cc dd t t' r, creg cc -> creg dd -> csim cc dd ->
      csim (ceval t rho delta) (ceval t' rho' delta') ->
      cper X rho (dscons r delta) (cpapp cc r) (ceval t rho delta) <->
      cper X' rho' (dscons r delta') (cpapp dd r) (ceval t' rho' delta'))
      by (intros cc dd t t' r Rcc Rdd Hcd Ht; apply IHX;
          auto using creg_papp, creg_eval, csim_papp;
          exact (cclo_sim_path_line _ _ _ _ _ _ _ _ _ _ r HC)).
    split; intros (P & Q0 & Q0' & Q1 & Q1');
      (split; [intros sigma r; apply EL, P |]);
      (split; [apply (EE c d _ _ _ Rc Rd Hc S0), Q0 |]);
      (split; [apply (EE c' d' _ _ _ Rc' Rd' Hc' S0), Q0' |]);
      (split; [apply (EE c d _ _ _ Rc Rd Hc S1), Q1 | apply (EE c' d' _ _ _ Rc' Rd' Hc' S1), Q1']).
  - (* cteq at a path type *)
    assert (TL : forall sigma r,
      cteq X (cenv_shift sigma rho1) (dscons r (dcomp sigma delta1))
        X2 (cenv_shift sigma rho2) (dscons r (dcomp sigma delta2)) <->
      cteq X' (cenv_shift sigma rho1') (dscons r (dcomp sigma delta1'))
        X2' (cenv_shift sigma rho2') (dscons r (dcomp sigma delta2')))
      by (intros sigma r; apply IHXt; auto using cereg_shift;
          (eapply cclo_sim_path_line; apply cclo_sim_shift; eassumption)).
    assert (TE : forall r,
      cteq X rho1 (dscons r delta1) X2 rho2 (dscons r delta2) <->
      cteq X' rho1' (dscons r delta1') X2' rho2' (dscons r delta2'))
      by (intros r; apply IHXt; auto; eapply cclo_sim_path_line; eassumption).
    destruct (cclo_sim_path_ends _ _ _ _ _ _ _ _ _ _ HC1) as (S0 & S1).
    destruct (cclo_sim_path_ends _ _ _ _ _ _ _ _ _ _ HC2) as (U0 & U1).
    assert (PE : forall r t u t' u', csim (ceval t rho1 delta1) (ceval t' rho1' delta1') ->
      csim (ceval u rho2 delta2) (ceval u' rho2' delta2') ->
      cper X rho1 (dscons r delta1) (ceval t rho1 delta1) (ceval u rho2 delta2) <->
      cper X' rho1' (dscons r delta1') (ceval t' rho1' delta1') (ceval u' rho2' delta2'))
      by (intros r t u t' u' Ht Hu; apply IHX; auto using creg_eval;
          eapply cclo_sim_path_line; eassumption).
    split; intros (HL & H0 & H1 & Q0 & Q1);
      (split; [intros sigma r; apply TL, HL |]);
      (split; [apply TE, H0 |]); (split; [apply TE, H1 |]);
      (split; [apply (PE _ _ _ _ _ S0 U0), Q0 | apply (PE _ _ _ _ _ S1 U1), Q1]).
Qed.
