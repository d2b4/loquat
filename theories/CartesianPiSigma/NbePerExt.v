(** The relations of C1c's completeness model (NbePer.v) are
    extensional and Kripke: at regular environments, [cper] and [cteq]
    respect environments and computations equal pointwise and stages
    equal pointwise; and [cper] is closed under shifting by a stage.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46), whose PERs are on values that are syntax, so
    need no such laws; here values are functions of stages, which
    compose only up to pointwise equality, so the Kripke closure of the
    relations goes through extensionality, with the laws of
    NbeRegular.v.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeRegular, CartesianPiSigma.EvalStage,
    Stdlib.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Import EvalStage.
From Loquat.CartesianPiSigma Require Export NbeRegular.

Lemma cper_reg A rho delta c c' : cper A rho delta c c' -> creg c /\ creg c'.
Proof. destruct A; intros (R & R' & _); split; assumption. Qed.

(** * Extensionality *)

Theorem cper_ext A : forall rho rho' delta delta' c c' d d',
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  comp_eq c d -> comp_eq c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho' delta' d d'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros rho rho' delta delta' c c' d d' Gr Gr' Hr Hd Hc Hc' Rd Rd' (Rc & Rc' & H);
    (split; [exact Rd | split; [exact Rd' |]]).
  - intros sigma; destruct (H sigma) as (t & (m & Ht) & (m' & Ht')).
    exists t; split; [exists m | exists m']; intros k Hk.
    + rewrite <- (rnfo_req _ _ (Hc k sigma)); apply Ht, Hk.
    + rewrite <- (rnfo_req _ _ (Hc' k sigma)); apply Ht', Hk.
  - (* The arguments go back to the old environment, the results forward. *)
    intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    assert (G : forall rho, cereg rho -> cereg (cenv_ren xi (cenv_shift sigma rho)))
      by (intros; apply cereg_ren, cereg_shift; assumption).
    assert (E : forall rho rho', ceenv rho rho' ->
      ceenv (cenv_ren xi (cenv_shift sigma rho)) (cenv_ren xi (cenv_shift sigma rho')))
      by (intros; apply ceenv_ren, ceenv_shift; assumption).
    pose proof (IHA _ _ _ _ _ _ _ _ (G _ Gr') (G _ Gr) (E _ _ (ceenv_sym _ _ Hr))
      (dcomp_seq _ _ _ _ (seq_refl sigma) (seq_sym _ _ Hd)) (comp_eq_refl a) (comp_eq_refl a')
      Ra Ra' Ha) as Ha0.
    exact (IHB _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (G _ Gr)) (cereg_ccons _ _ Ra (G _ Gr'))
      (ceenv_ccons _ _ _ _ (comp_eq_refl a) (E _ _ Hr)) (dcomp_seq _ _ _ _ (seq_refl sigma) Hd)
      (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift _ _ _ Hc)) (comp_eq_refl a))
      (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift _ _ _ Hc')) (comp_eq_refl a'))
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rd)) Ra)
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rd')) Ra') (H xi sigma a a' Ha0)).
  - destruct H as (H1 & H2). split.
    + eapply IHA; [exact Gr | exact Gr' | exact Hr | exact Hd | apply comp_eq_fst, Hc
        | apply comp_eq_fst, Hc' | apply creg_fst, Rd | apply creg_fst, Rd' | exact H1].
    + eapply IHB; [| | | exact Hd | apply comp_eq_snd, Hc | apply comp_eq_snd, Hc'
        | apply creg_snd, Rd | apply creg_snd, Rd' | exact H2].
      * apply cereg_ccons; [apply creg_fst, Rc | exact Gr].
      * apply cereg_ccons; [apply creg_fst, Rd | exact Gr'].
      * apply ceenv_ccons; [apply comp_eq_fst, Hc | exact Hr].
  - destruct H as (P & E0 & E0' & E1 & E1').
    assert (Ge : forall t delta, creg (ceval t rho' delta)) by (intros; apply creg_eval, Gr').
    split; [| repeat split].
    + intros sigma r. eapply IHA; [apply cereg_shift, Gr | apply cereg_shift, Gr'
        | apply ceenv_shift, Hr | apply dscons_seq, dcomp_seq; [apply seq_refl | exact Hd]
        | apply comp_eq_papp, comp_eq_shift, Hc | apply comp_eq_papp, comp_eq_shift, Hc'
        | apply creg_papp, creg_shift, Rd | apply creg_papp, creg_shift, Rd' | apply P].
    + exact (IHA _ _ _ _ _ _ _ _ Gr Gr' Hr (dscons_seq _ _ _ Hd) (comp_eq_papp _ _ _ Hc)
        (comp_eq_eval _ _ _ _ _ Hr Hd) (creg_papp _ _ Rd) (Ge _ _) E0).
    + exact (IHA _ _ _ _ _ _ _ _ Gr Gr' Hr (dscons_seq _ _ _ Hd) (comp_eq_papp _ _ _ Hc')
        (comp_eq_eval _ _ _ _ _ Hr Hd) (creg_papp _ _ Rd') (Ge _ _) E0').
    + exact (IHA _ _ _ _ _ _ _ _ Gr Gr' Hr (dscons_seq _ _ _ Hd) (comp_eq_papp _ _ _ Hc)
        (comp_eq_eval _ _ _ _ _ Hr Hd) (creg_papp _ _ Rd) (Ge _ _) E1).
    + exact (IHA _ _ _ _ _ _ _ _ Gr Gr' Hr (dscons_seq _ _ _ Hd) (comp_eq_papp _ _ _ Hc')
        (comp_eq_eval _ _ _ _ _ Hr Hd) (creg_papp _ _ Rd') (Ge _ _) E1').
Qed.

Theorem cteq_ext A : forall A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2',
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  ceenv rho1 rho1' -> seq delta1 delta1' -> ceenv rho2 rho2' -> seq delta2 delta2' ->
  cteq A rho1 delta1 A' rho2 delta2 -> cteq A rho1' delta1' A' rho2' delta2'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros A'' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' G1 G1' G2 G2' E1 S1 E2 S2 H;
    destruct A'' as [| A' B' | A' B' | A' a0' a1']; try contradiction H.
  - exact I.
  - destruct H as (HA & HB).
    assert (G : forall xi sigma rho, cereg rho -> cereg (cenv_ren xi (cenv_shift sigma rho)))
      by (intros; apply cereg_ren, cereg_shift; assumption).
    assert (E : forall xi sigma rho rho', ceenv rho rho' ->
      ceenv (cenv_ren xi (cenv_shift sigma rho)) (cenv_ren xi (cenv_shift sigma rho')))
      by (intros; apply ceenv_ren, ceenv_shift; assumption).
    assert (S : forall sigma delta delta', seq delta delta' ->
      seq (dcomp sigma delta) (dcomp sigma delta'))
      by (intros; apply dcomp_seq; [apply seq_refl | assumption]).
    split.
    + intros xi sigma. exact (IHA _ _ _ _ _ _ _ _ _ (G _ _ _ G1) (G _ _ _ G1') (G _ _ _ G2)
        (G _ _ _ G2') (E _ _ _ _ E1) (S _ _ _ S1) (E _ _ _ _ E2) (S _ _ _ S2) (HA xi sigma)).
    + intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      pose proof (cper_ext _ _ _ _ _ _ _ _ _ (G xi sigma _ G1') (G xi sigma _ G1)
        (E xi sigma _ _ (ceenv_sym _ _ E1)) (S _ _ _ (seq_sym _ _ S1)) (comp_eq_refl a)
        (comp_eq_refl a') Ra Ra' Ha) as Ha0.
      exact (IHB _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (G _ _ _ G1))
        (cereg_ccons _ _ Ra (G _ _ _ G1')) (cereg_ccons _ _ Ra' (G _ _ _ G2))
        (cereg_ccons _ _ Ra' (G _ _ _ G2')) (ceenv_ccons _ _ _ _ (comp_eq_refl a) (E _ _ _ _ E1))
        (S _ _ _ S1) (ceenv_ccons _ _ _ _ (comp_eq_refl a') (E _ _ _ _ E2)) (S _ _ _ S2)
        (HB xi sigma a a' Ha0)).
  - destruct H as (HA & HB).
    split; [exact (IHA _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 S1 E2 S2 HA) |].
    intros a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    pose proof (cper_ext _ _ _ _ _ _ _ _ _ G1' G1 (ceenv_sym _ _ E1) (seq_sym _ _ S1)
      (comp_eq_refl a) (comp_eq_refl a') Ra Ra' Ha) as Ha0.
    exact (IHB _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G1) (cereg_ccons _ _ Ra G1')
      (cereg_ccons _ _ Ra' G2) (cereg_ccons _ _ Ra' G2')
      (ceenv_ccons _ _ _ _ (comp_eq_refl a) E1) S1 (ceenv_ccons _ _ _ _ (comp_eq_refl a') E2) S2
      (HB a a' Ha0)).
  - destruct H as (HS & H0 & H1 & Q0 & Q1).
    split; [| split; [| split; [| split]]].
    + intros sigma r. apply (IHA _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
        (cereg_shift _ _ G2) (cereg_shift _ _ G2') (ceenv_shift _ _ _ E1)
        (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl sigma) S1)) (ceenv_shift _ _ _ E2)
        (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl sigma) S2)) (HS sigma r)).
    + exact (IHA _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 (dscons_seq _ _ _ S1) E2
        (dscons_seq _ _ _ S2) H0).
    + exact (IHA _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 (dscons_seq _ _ _ S1) E2
        (dscons_seq _ _ _ S2) H1).
    + exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1' E1 (dscons_seq _ _ _ S1)
        (comp_eq_eval _ _ _ _ _ E1 S1) (comp_eq_eval _ _ _ _ _ E2 S2) (creg_eval _ _ _ G1')
        (creg_eval _ _ _ G2') Q0).
    + exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1' E1 (dscons_seq _ _ _ S1)
        (comp_eq_eval _ _ _ _ _ E1 S1) (comp_eq_eval _ _ _ _ _ E2 S2) (creg_eval _ _ _ G1')
        (creg_eval _ _ _ G2') Q1).
Qed.

(** * Shifting by a stage *)

Lemma comp_eq_eval_shift t rho delta tau :
  cereg rho ->
  comp_eq (comp_shift tau (ceval t rho delta)) (ceval t (cenv_shift tau rho) (dcomp tau delta)).
Proof.
  intros H m s; apply rrel_req, (eval_nat m t (cat rho m) delta tau (fun k => proj2 (H k) m)), seq_refl.
Qed.

Theorem cper_shift A : forall rho delta c c' tau, cereg rho -> cper A rho delta c c' ->
  cper A (cenv_shift tau rho) (dcomp tau delta) (comp_shift tau c) (comp_shift tau c').
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros rho delta c c' tau Gr (Rc & Rc' & H);
    (split; [apply creg_shift, Rc | split; [apply creg_shift, Rc' |]]).
  - intros sigma; exact (H (dcomp sigma tau)).
  - (* Shifting by [σ] after [τ] is shifting by their composite. *)
    intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    assert (G1 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho))))
      by (apply cereg_ren, cereg_shift, cereg_shift, Gr).
    assert (G2 : cereg (cenv_ren xi (cenv_shift (dcomp sigma tau) rho)))
      by (apply cereg_ren, cereg_shift, Gr).
    pose proof (ceenv_ren xi _ _ (ceenv_shift_comp sigma tau rho Gr)) as E.
    pose proof (cper_ext _ _ _ _ _ _ _ _ _ G1 G2 E (seq_sym _ _ (dcomp_assoc sigma tau delta))
      (comp_eq_refl a) (comp_eq_refl a') Ra Ra' Ha) as Ha0.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G2) (cereg_ccons _ _ Ra G1)
      (ceenv_ccons _ _ _ _ (comp_eq_refl a) (ceenv_sym _ _ E)) (dcomp_assoc sigma tau delta)
      (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c Rc)))
        (comp_eq_refl a))
      (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c' Rc')))
        (comp_eq_refl a'))
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_shift _ _ Rc))) Ra)
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_shift _ _ Rc'))) Ra')
      (H xi (dcomp sigma tau) a a' Ha0)).
  - destruct H as (H1 & H2). split; [exact (IHA _ _ _ _ tau Gr H1) |].
    assert (Gf : cereg (ccons (cfst c) rho))
      by (apply cereg_ccons; [apply creg_fst, Rc | exact Gr]).
    refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gf) _ _ (seq_refl _)
      (comp_eq_shift_snd _ _ Rc) (comp_eq_shift_snd _ _ Rc')
      (creg_snd _ (creg_shift _ _ Rc)) (creg_snd _ (creg_shift _ _ Rc'))
      (IHB _ _ _ _ tau Gf H2)).
    + apply cereg_ccons; [apply creg_fst, creg_shift, Rc | apply cereg_shift, Gr].
    + intros [| k]; apply comp_eq_refl.
  - destruct H as (P & E0 & E0' & E1 & E1').
    assert (D : forall r,
      seq (dcomp tau (dscons r delta)) (dscons (dsubst tau r) (dcomp tau delta)))
      by (intros r [| n]; reflexivity).
    (* An endpoint, shifted by [τ], is the endpoint of the shifted type. *)
    assert (Q : forall t c r, creg c ->
      cper A rho (dscons r delta) (cpapp c r) (ceval t rho delta) ->
      cper A (cenv_shift tau rho) (dscons (dsubst tau r) (dcomp tau delta))
        (cpapp (comp_shift tau c) (dsubst tau r))
        (ceval t (cenv_shift tau rho) (dcomp tau delta))).
    { intros t c0 r R0 E.
      assert (C : comp_eq (comp_shift tau (cpapp c0 r)) (cpapp (comp_shift tau c0) (dsubst tau r)))
        by (intros m s; unfold comp_shift, cpapp, vshift; rewrite dsubst_dcomp; apply req_refl).
      exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr)
        (ceenv_refl _) (D r) C (comp_eq_eval_shift _ _ _ _ Gr)
        (creg_papp _ _ (creg_shift _ _ R0)) (creg_eval _ _ _ (cereg_shift _ _ Gr))
        (IHA _ _ _ _ tau Gr E)). }
    split; [| split; [apply (Q _ _ d0 Rc E0) | split; [apply (Q _ _ d0 Rc' E0')
      | split; [apply (Q _ _ d1 Rc E1) | apply (Q _ _ d1 Rc' E1')]]]].
    intros sigma r.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr)
      (cereg_shift _ _ (cereg_shift _ _ Gr))
      (ceenv_sym _ _ (ceenv_shift_comp sigma tau rho Gr))
      (dscons_seq _ _ _ (dcomp_assoc sigma tau delta))
      (comp_eq_papp _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c Rc)))
      (comp_eq_papp _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c' Rc')))
      (creg_papp _ _ (creg_shift _ _ (creg_shift _ _ Rc)))
      (creg_papp _ _ (creg_shift _ _ (creg_shift _ _ Rc'))) (P (dcomp sigma tau) r)).
Qed.
