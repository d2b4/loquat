(** The relations of C1c's completeness model (NbePer.v) are
    extensional and Kripke: at regular environments, [cper] and [cteq]
    respect environments and computations equal pointwise and stages
    equal pointwise, proved together as [cper] at [Σ] asks [cteq] of
    its family. Closure under shifting by a stage is in NbePerShift.v.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46), whose PERs are on values that are syntax, so
    need no such laws; here values are functions of stages, which
    compose only up to pointwise equality, so the Kripke closure of the
    relations goes through extensionality, with the laws of
    NbeRegular.v.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeRegular.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export NbeRegular.

Lemma cper_reg A rho delta c c' : cper A rho delta c c' -> creg c /\ creg c'.
Proof. destruct A; intros (R & R' & _); split; assumption. Qed.

(** * Extensionality *)

Definition cper_ext_at (A : ty) : Prop := forall rho rho' delta delta' c c' d d',
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  comp_eq c d -> comp_eq c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho' delta' d d'.

Definition cteq_ext_at (A : ty) : Prop :=
  forall A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2',
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  ceenv rho1 rho1' -> seq delta1 delta1' -> ceenv rho2 rho2' -> seq delta2 delta2' ->
  cteq A rho1 delta1 A' rho2 delta2 -> cteq A rho1' delta1' A' rho2' delta2'.

(** [cper] at [Σ] asks [cteq] of its family, so both laws are proved
    in one induction. *)
Theorem cper_cteq_ext A : cper_ext_at A /\ cteq_ext_at A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    try destruct IHA as (IHA & IHAt); try destruct IHB as (IHB & IHBt);
    (assert (G : forall xi sigma rho, cereg rho -> cereg (cenv_ren xi (cenv_shift sigma rho)))
      by (intros; apply cereg_ren, cereg_shift; assumption));
    (assert (E : forall xi sigma rho rho', ceenv rho rho' ->
      ceenv (cenv_ren xi (cenv_shift sigma rho)) (cenv_ren xi (cenv_shift sigma rho')))
      by (intros; apply ceenv_ren, ceenv_shift; assumption));
    (assert (S : forall sigma delta delta', seq delta delta' ->
      seq (dcomp sigma delta) (dcomp sigma delta'))
      by (intros; apply dcomp_seq; [apply seq_refl | assumption]));
    (split;
    [intros rho rho' delta delta' c c' d d' Gr Gr' Hr Hd Hc Hc' Rd Rd' (Rc & Rc' & H);
     (split; [exact Rd | split; [exact Rd' |]])
    |intros A'' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' G1 G1' G2 G2' E1 S1 E2 S2 H;
     destruct A'' as [| A' B' | A' B' | A' a0' a1']; try contradiction H]).
  - intros sigma; destruct (H sigma) as (t & (m & Ht) & (m' & Ht')).
    exists t; split; [exists m | exists m']; intros k Hk.
    + rewrite <- (rnfo_req _ _ (Hc k sigma)); apply Ht, Hk.
    + rewrite <- (rnfo_req _ _ (Hc' k sigma)); apply Ht', Hk.
  - exact I.
  - (* The arguments go back to the old environment, the results forward. *)
    intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    pose proof (IHA _ _ _ _ _ _ _ _ (G xi sigma _ Gr') (G xi sigma _ Gr)
      (E xi sigma _ _ (ceenv_sym _ _ Hr)) (S _ _ _ (seq_sym _ _ Hd)) (comp_eq_refl a)
      (comp_eq_refl a') Ra Ra' Ha) as Ha0.
    exact (IHB _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (G _ _ _ Gr)) (cereg_ccons _ _ Ra (G _ _ _ Gr'))
      (ceenv_ccons _ _ _ _ (comp_eq_refl a) (E _ _ _ _ Hr)) (S _ _ _ Hd)
      (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift _ _ _ Hc)) (comp_eq_refl a))
      (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift _ _ _ Hc')) (comp_eq_refl a'))
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rd)) Ra)
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rd')) Ra') (H xi sigma a a' Ha0)).
  - destruct H as (HA & HB).
    split.
    + intros xi sigma. exact (IHAt _ _ _ _ _ _ _ _ _ (G _ _ _ G1) (G _ _ _ G1') (G _ _ _ G2)
        (G _ _ _ G2') (E _ _ _ _ E1) (S _ _ _ S1) (E _ _ _ _ E2) (S _ _ _ S2) (HA xi sigma)).
    + intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      pose proof (IHA _ _ _ _ _ _ _ _ (G xi sigma _ G1') (G xi sigma _ G1)
        (E xi sigma _ _ (ceenv_sym _ _ E1)) (S _ _ _ (seq_sym _ _ S1)) (comp_eq_refl a)
        (comp_eq_refl a') Ra Ra' Ha) as Ha0.
      exact (IHBt _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (G _ _ _ G1))
        (cereg_ccons _ _ Ra (G _ _ _ G1')) (cereg_ccons _ _ Ra' (G _ _ _ G2))
        (cereg_ccons _ _ Ra' (G _ _ _ G2')) (ceenv_ccons _ _ _ _ (comp_eq_refl a) (E _ _ _ _ E1))
        (S _ _ _ S1) (ceenv_ccons _ _ _ _ (comp_eq_refl a') (E _ _ _ _ E2)) (S _ _ _ S2)
        (HB xi sigma a a' Ha0)).
  - destruct H as (H1 & H2 & N). split; [| split].
    + eapply IHA; [exact Gr | exact Gr' | exact Hr | exact Hd | apply comp_eq_fst, Hc
        | apply comp_eq_fst, Hc' | apply creg_fst, Rd | apply creg_fst, Rd' | exact H1].
    + eapply IHB; [| | | exact Hd | apply comp_eq_snd, Hc | apply comp_eq_snd, Hc'
        | apply creg_snd, Rd | apply creg_snd, Rd' | exact H2].
      * apply cereg_ccons; [apply creg_fst, Rc | exact Gr].
      * apply cereg_ccons; [apply creg_fst, Rd | exact Gr'].
      * apply ceenv_ccons; [apply comp_eq_fst, Hc | exact Hr].
    + (* A neutral reading of [d] is one of [c], at a pointwise equal
         environment and stage. *)
      intros dd xi sigma m A1 B1 rho1 delta1 e Hdd Hm a a' Ha.
      assert (Hx : exists cc, (cc = c \/ cc = c') /\ comp_eq cc dd /\ creg cc /\ creg dd)
        by (destruct Hdd as [-> | ->];
            [exists c; exact (conj (or_introl eq_refl) (conj Hc (conj Rc Rd)))
            | exists c'; exact (conj (or_intror eq_refl) (conj Hc' (conj Rc' Rd')))]).
      destruct Hx as (cc & Hcc & Ecd & Rcc & Rdd).
      pose proof (proj2 (Ecd m sigma)) as L. rewrite Hm in L.
      destruct (rle_ne_inv _ _ _ _ _ L) as (rho1' & delta1' & Hm' & Sd).
      destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      pose proof (IHA _ _ _ _ _ _ _ _ (G xi sigma _ Gr') (G xi sigma _ Gr)
        (E xi sigma _ _ (ceenv_sym _ _ Hr)) (S _ _ _ (seq_sym _ _ Hd)) (comp_eq_refl a)
        (comp_eq_refl a') Ra Ra' Ha) as Ha0.
      exact (IHBt _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (G _ _ _ Gr))
        (cereg_ccons _ _ Ra (G _ _ _ Gr'))
        (cereg_ccons _ _ Ra' (cereg_ren _ _ (cereg_cne _ _ Rcc)))
        (cereg_ccons _ _ Ra' (cereg_ren _ _ (cereg_cne _ _ Rdd)))
        (ceenv_ccons _ _ _ _ (comp_eq_refl a) (E _ _ _ _ Hr)) (S _ _ _ Hd)
        (ceenv_ccons _ _ _ _ (comp_eq_refl a') (ceenv_ren _ _ _ (ceenv_cne _ _ _ Ecd)))
        (seq_sym _ _ Sd) (N cc xi sigma m A1 B1 rho1' delta1' e Hcc Hm' a a' Ha0)).
  - destruct H as (HA0 & HB0 & HA & HB).
    split; [exact (IHAt _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 S1 E2 S2 HA0) |].
    split.
    { intros a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      pose proof (IHA _ _ _ _ _ _ _ _ G1' G1 (ceenv_sym _ _ E1) (seq_sym _ _ S1)
        (comp_eq_refl a) (comp_eq_refl a') Ra Ra' Ha) as Ha0.
      exact (IHBt _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G1) (cereg_ccons _ _ Ra G1')
        (cereg_ccons _ _ Ra' G2) (cereg_ccons _ _ Ra' G2')
        (ceenv_ccons _ _ _ _ (comp_eq_refl a) E1) S1
        (ceenv_ccons _ _ _ _ (comp_eq_refl a') E2) S2 (HB0 a a' Ha0)). }
    split.
    + intros xi sigma. exact (IHAt _ _ _ _ _ _ _ _ _ (G _ _ _ G1) (G _ _ _ G1') (G _ _ _ G2)
        (G _ _ _ G2') (E _ _ _ _ E1) (S _ _ _ S1) (E _ _ _ _ E2) (S _ _ _ S2) (HA xi sigma)).
    + intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      pose proof (IHA _ _ _ _ _ _ _ _ (G xi sigma _ G1') (G xi sigma _ G1)
        (E xi sigma _ _ (ceenv_sym _ _ E1)) (S _ _ _ (seq_sym _ _ S1)) (comp_eq_refl a)
        (comp_eq_refl a') Ra Ra' Ha) as Ha0.
      exact (IHBt _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (G _ _ _ G1))
        (cereg_ccons _ _ Ra (G _ _ _ G1')) (cereg_ccons _ _ Ra' (G _ _ _ G2))
        (cereg_ccons _ _ Ra' (G _ _ _ G2')) (ceenv_ccons _ _ _ _ (comp_eq_refl a) (E _ _ _ _ E1))
        (S _ _ _ S1) (ceenv_ccons _ _ _ _ (comp_eq_refl a') (E _ _ _ _ E2)) (S _ _ _ S2)
        (HB xi sigma a a' Ha0)).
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
  - destruct H as (HS & H0 & H1 & Q0 & Q1).
    split; [| split; [| split; [| split]]].
    + intros sigma r. apply (IHAt _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
        (cereg_shift _ _ G2) (cereg_shift _ _ G2') (ceenv_shift _ _ _ E1)
        (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl sigma) S1)) (ceenv_shift _ _ _ E2)
        (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl sigma) S2)) (HS sigma r)).
    + exact (IHAt _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 (dscons_seq _ _ _ S1) E2
        (dscons_seq _ _ _ S2) H0).
    + exact (IHAt _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 (dscons_seq _ _ _ S1) E2
        (dscons_seq _ _ _ S2) H1).
    + exact (IHA _ _ _ _ _ _ _ _ G1 G1' E1 (dscons_seq _ _ _ S1)
        (comp_eq_eval _ _ _ _ _ E1 S1) (comp_eq_eval _ _ _ _ _ E2 S2) (creg_eval _ _ _ G1')
        (creg_eval _ _ _ G2') Q0).
    + exact (IHA _ _ _ _ _ _ _ _ G1 G1' E1 (dscons_seq _ _ _ S1)
        (comp_eq_eval _ _ _ _ _ E1 S1) (comp_eq_eval _ _ _ _ _ E2 S2) (creg_eval _ _ _ G1')
        (creg_eval _ _ _ G2') Q1).
Qed.

Corollary cper_ext A : cper_ext_at A.
Proof. apply cper_cteq_ext. Qed.

Corollary cteq_ext A : cteq_ext_at A.
Proof. apply cper_cteq_ext. Qed.
