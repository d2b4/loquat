(** C1c's relations of NbePer.v respect the cofinal order of
    Computations.v: at regular environments, [cper] relates
    computations, under environments, each below some fuel of the other
    and the other below it, as it relates the originals, and [cteq]
    relates closures under such environments as it relates the
    originals; the two are proved together, as [cper] at [Σ] asks
    [cteq] of its family.
    Regular computations are monotone in the fuel (NbePer.v), so that
    application, whose argument is read at the function's fuel,
    preserves the order.

    Source: Written here, following the induction of C1c's NbeSim.v,
    whose invariance under similarity gives NbePerExt.v's [cper_ext] at
    pointwise equality; restated here for the cofinal order.
    Why: a neutral path's endpoint is its type's endpoint evaluated with
    one fuel less (Evaluation.v's [vpapp]), so reflection of neutrals
    relates computations only up to this order.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbePerExt, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianPiSigma Require Export NbePerExt.

(** * Cofinal equivalence *)

Definition ccof (c d : comp) : Prop := cle c d /\ cle d c.
Definition cenv_cof (rho rho' : cenv) : Prop := cenv_le rho rho' /\ cenv_le rho' rho.

Lemma ccof_refl c : ccof c c.
Proof. split; apply cle_refl. Qed.

Lemma ccof_sym c d : ccof c d -> ccof d c.
Proof. intros []; split; assumption. Qed.

Lemma ccof_trans c d e : ccof c d -> ccof d e -> ccof c e.
Proof. intros [H1 H2] [H3 H4]; split; eapply cle_trans; eassumption. Qed.

Lemma cenv_cof_sym rho rho' : cenv_cof rho rho' -> cenv_cof rho' rho.
Proof. intros []; split; assumption. Qed.

Lemma cenv_cof_refl rho : cenv_cof rho rho.
Proof. split; apply cenv_le_refl. Qed.

Lemma cenv_mono_reg rho : cereg rho -> cenv_mono rho.
Proof. intros H k; apply H. Qed.

Lemma ccof_shift tau c d : ccof c d -> ccof (comp_shift tau c) (comp_shift tau d).
Proof. intros []; split; apply cle_shift; assumption. Qed.

Lemma ccof_ren xi c d : ccof c d -> ccof (cren xi c) (cren xi d).
Proof. intros []; split; apply cle_ren; assumption. Qed.

Lemma ccof_app f f' x x' : creg f -> creg f' -> creg x -> creg x' ->
  ccof f f' -> ccof x x' -> ccof (capp f x) (capp f' x').
Proof.
  intros (Mf & _) (Mf' & _) (Mx & _) (Mx' & _) [] []; split; apply cle_app; assumption.
Qed.

Lemma ccof_fst c d : ccof c d -> ccof (cfst c) (cfst d).
Proof. intros []; split; apply cle_fst; assumption. Qed.

Lemma ccof_snd c d : ccof c d -> ccof (csnd c) (csnd d).
Proof. intros []; split; apply cle_snd; assumption. Qed.

Lemma ccof_papp c d r : creg c -> creg d -> ccof c d -> ccof (cpapp c r) (cpapp d r).
Proof. intros (Mc & _) (Md & _) []; split; apply cle_papp; assumption. Qed.

Lemma ccof_eval t rho rho' delta : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  ccof (ceval t rho delta) (ceval t rho' delta).
Proof.
  intros G G' []; split; apply cle_eval; try assumption; apply cenv_mono_reg; assumption.
Qed.

Lemma cenv_cof_shift tau rho rho' :
  cenv_cof rho rho' -> cenv_cof (cenv_shift tau rho) (cenv_shift tau rho').
Proof. intros []; split; apply cenv_le_shift; assumption. Qed.

Lemma cenv_cof_ren xi rho rho' :
  cenv_cof rho rho' -> cenv_cof (cenv_ren xi rho) (cenv_ren xi rho').
Proof. intros []; split; apply cenv_le_ren; assumption. Qed.

Lemma cenv_cof_ccons x x' rho rho' : creg x -> creg x' -> cereg rho -> cereg rho' ->
  ccof x x' -> cenv_cof rho rho' -> cenv_cof (ccons x rho) (ccons x' rho').
Proof.
  intros (Mx & _) (Mx' & _) G G' [] []; split; apply cenv_le_ccons; try assumption;
    apply cenv_mono_reg; assumption.
Qed.

(** * Normal forms at [bool] *)

Lemma cnf_cle c d sigma t : cmono d -> cle c d -> cnf c sigma t -> cnf d sigma t.
Proof.
  intros Hd H (m & Hc). destruct (H m) as (m1 & H1). exists m1; intros m' Hm.
  apply (rnfo_le (c m sigma)); [apply (cle_up d m1 m' (c m) Hd H1 Hm) | apply Hc; lia].
Qed.

(** * The relations respect cofinal equivalence *)

Lemma cenv_le_cne c d sigma : cle c d -> cenv_le (cne_env c sigma) (cne_env d sigma).
Proof.
  intros H m. destruct (H m) as (m' & Hm). exists m'; intros k s; apply rd_env_rle, Hm.
Qed.

Lemma cenv_cof_cne c d sigma : ccof c d -> cenv_cof (cne_env c sigma) (cne_env d sigma).
Proof. intros []; split; apply cenv_le_cne; assumption. Qed.

Definition cper_cle_at (A : ty) : Prop := forall rho rho' delta c c' d d',
  cereg rho -> cereg rho' -> cenv_cof rho rho' -> ccof c d -> ccof c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho' delta d d'.

Definition cteq_cle_at (A : ty) : Prop := forall A' rho1 rho1' delta1 rho2 rho2' delta2,
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cenv_cof rho1 rho1' -> cenv_cof rho2 rho2' ->
  cteq A rho1 delta1 A' rho2 delta2 -> cteq A rho1' delta1 A' rho2' delta2.

(** [cper] at [Σ] asks [cteq] of its family, so both laws are proved
    in one induction. *)
Theorem cper_cteq_cle A : cper_cle_at A /\ cteq_cle_at A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    try destruct IHA as (IHA & IHAt); try destruct IHB as (IHB & IHBt);
    (assert (KG : forall xi sigma rho, cereg rho -> cereg (cenv_ren xi (cenv_shift sigma rho)))
      by (intros; apply cereg_ren, cereg_shift; assumption));
    (assert (KE : forall xi sigma rho rho', cenv_cof rho rho' ->
      cenv_cof (cenv_ren xi (cenv_shift sigma rho)) (cenv_ren xi (cenv_shift sigma rho')))
      by (intros; apply cenv_cof_ren, cenv_cof_shift; assumption));
    (split;
    [intros rho rho' delta c c' d d' G G' E Hd Hd' Rd Rd' (Rc & Rc' & H);
     (split; [exact Rd | split; [exact Rd' |]])
    |intros A'' rho1 rho1' delta1 rho2 rho2' delta2 G1 G1' G2 G2' E1 E2 H;
     destruct A'' as [| A' B' | A' B' | A' a0' a1']; try contradiction H]).
  - destruct H as (S & S' & H).
    assert (ES : forall x y, creg x -> creg y -> ccof x y -> cbool x -> cbool y).
    { intros x y Rx Ry (L1 & L2) Bx; apply (cbool_cnf x); [| | | exact Bx]; intros.
      - eapply cnf_cle; [apply Ry | exact L1 | assumption].
      - eapply cnf_cle; [apply Rx | exact L2 | assumption].
      - destruct (L2 m) as (m' & L); exact (rnfs_le _ _ (L sigma) (proj1 Bx m' sigma)). }
    split; [exact (ES _ _ Rc Rd Hd S) | split; [exact (ES _ _ Rc' Rd' Hd' S') |]].
    intros sigma. destruct (H sigma) as (t & H1 & H2).
    exists t; split; [eapply cnf_cle; [apply Rd | apply Hd | exact H1]
      | eapply cnf_cle; [apply Rd' | apply Hd' | exact H2]].
  - exact I.
  - intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho)))
      by (apply cereg_ren, cereg_shift, G).
    assert (G2 : cereg (cenv_ren xi (cenv_shift sigma rho')))
      by (apply cereg_ren, cereg_shift, G').
    pose proof (cenv_cof_ren xi _ _ (cenv_cof_shift sigma _ _ E)) as E1.
    assert (Aa : ccof a a) by (split; apply cle_refl).
    assert (Aa' : ccof a' a') by (split; apply cle_refl).
    pose proof (IHA _ _ _ _ _ _ _ G2 G1 (cenv_cof_sym _ _ E1) Aa Aa' Ra Ra' Ha) as Ha0.
    refine (IHB _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G1) (cereg_ccons _ _ Ra G2)
      (cenv_cof_ccons _ _ _ _ Ra Ra G1 G2 Aa E1) _ _ _ _ (H xi sigma a a' Ha0)).
    + apply ccof_app; try assumption;
        [apply creg_ren, creg_shift, Rc | apply creg_ren, creg_shift, Rd |].
      apply ccof_ren, ccof_shift, Hd.
    + apply ccof_app; try assumption;
        [apply creg_ren, creg_shift, Rc' | apply creg_ren, creg_shift, Rd' |].
      apply ccof_ren, ccof_shift, Hd'.
    + apply creg_app; [apply creg_ren, creg_shift, Rd | exact Ra].
    + apply creg_app; [apply creg_ren, creg_shift, Rd' | exact Ra'].
  - destruct H as (HA & HB). split.
    + intros xi sigma. exact (IHAt _ _ _ _ _ _ _ (KG _ _ _ G1) (KG _ _ _ G1') (KG _ _ _ G2)
        (KG _ _ _ G2') (KE _ _ _ _ E1) (KE _ _ _ _ E2) (HA xi sigma)).
    + intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      assert (Aa : ccof a a) by (split; apply cle_refl).
      assert (Aa' : ccof a' a') by (split; apply cle_refl).
      pose proof (IHA _ _ _ _ _ _ _ (KG _ _ _ G1') (KG _ _ _ G1)
        (cenv_cof_sym _ _ (KE xi sigma _ _ E1)) Aa Aa' Ra Ra' Ha) as Ha0.
      exact (IHBt _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (KG _ _ _ G1))
        (cereg_ccons _ _ Ra (KG _ _ _ G1')) (cereg_ccons _ _ Ra' (KG _ _ _ G2))
        (cereg_ccons _ _ Ra' (KG _ _ _ G2'))
        (cenv_cof_ccons _ _ _ _ Ra Ra (KG _ _ _ G1) (KG _ _ _ G1') Aa (KE _ _ _ _ E1))
        (cenv_cof_ccons _ _ _ _ Ra' Ra' (KG _ _ _ G2) (KG _ _ _ G2') Aa' (KE _ _ _ _ E2))
        (HB xi sigma a a' Ha0)).
  - destruct H as (H1 & H2 & N). split; [| split].
    + exact (IHA _ _ _ _ _ _ _ G G' E (ccof_fst _ _ Hd) (ccof_fst _ _ Hd')
        (creg_fst _ Rd) (creg_fst _ Rd') H1).
    + apply (IHB _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) G)
        (cereg_ccons _ _ (creg_fst _ Rd) G')
        (cenv_cof_ccons _ _ _ _ (creg_fst _ Rc) (creg_fst _ Rd) G G' (ccof_fst _ _ Hd) E)
        (ccof_snd _ _ Hd) (ccof_snd _ _ Hd') (creg_snd _ Rd) (creg_snd _ Rd') H2).
    + (* A neutral reading of [d] is one of [c] at some fuel, with
         cofinal environments. *)
      intros dd xi sigma m A1 B1 rho1 delta1 e Hdd Hm a a' Ha.
      assert (Hx : exists cc, (cc = c \/ cc = c') /\ ccof cc dd /\ creg cc /\ creg dd)
        by (destruct Hdd as [-> | ->];
            [exists c; exact (conj (or_introl eq_refl) (conj Hd (conj Rc Rd)))
            | exists c'; exact (conj (or_intror eq_refl) (conj Hd' (conj Rc' Rd')))]).
      destruct Hx as (cc & Hcc & Ccd & Rcc & Rdd).
      destruct (proj2 Ccd m) as (m' & L). specialize (L sigma). rewrite Hm in L.
      destruct (rle_ne_inv _ _ _ _ _ L) as (rho1' & delta1' & Hm' & Sd).
      destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho)))
        by (apply cereg_ren, cereg_shift, G).
      assert (G2 : cereg (cenv_ren xi (cenv_shift sigma rho')))
        by (apply cereg_ren, cereg_shift, G').
      pose proof (cenv_cof_ren xi _ _ (cenv_cof_shift sigma _ _ E)) as E1.
      assert (Aa : ccof a a) by (split; apply cle_refl).
      assert (Aa' : ccof a' a') by (split; apply cle_refl).
      pose proof (IHA _ _ _ _ _ _ _ G2 G1 (cenv_cof_sym _ _ E1) Aa Aa' Ra Ra' Ha) as Ha0.
      pose proof (cereg_ren xi _ (cereg_cne _ sigma Rcc)) as Gc.
      pose proof (cereg_ren xi _ (cereg_cne _ sigma Rdd)) as Gd.
      pose proof (N cc xi sigma m' A1 B1 rho1' delta1' e Hcc Hm' a a' Ha0) as T.
      apply (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G1) (cereg_ccons _ _ Ra G1)
        (cereg_ccons _ _ Ra' Gc) (cereg_ccons _ _ Ra' Gc) (ceenv_refl _) (seq_refl _)
        (ceenv_refl _) (seq_sym _ _ Sd)) in T.
      exact (IHBt _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G1) (cereg_ccons _ _ Ra G2)
        (cereg_ccons _ _ Ra' Gc) (cereg_ccons _ _ Ra' Gd)
        (cenv_cof_ccons _ _ _ _ Ra Ra G1 G2 Aa E1)
        (cenv_cof_ccons _ _ _ _ Ra' Ra' Gc Gd Aa'
          (cenv_cof_ren xi _ _ (cenv_cof_cne _ _ sigma Ccd))) T).
  - destruct H as (HA0 & HB0 & HA & HB).
    split; [exact (IHAt _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 HA0) |].
    split.
    { intros a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      assert (Aa : ccof a a) by (split; apply cle_refl).
      assert (Aa' : ccof a' a') by (split; apply cle_refl).
      pose proof (IHA _ _ _ _ _ _ _ G1' G1 (cenv_cof_sym _ _ E1) Aa Aa' Ra Ra' Ha) as Ha0.
      exact (IHBt _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G1) (cereg_ccons _ _ Ra G1')
        (cereg_ccons _ _ Ra' G2) (cereg_ccons _ _ Ra' G2')
        (cenv_cof_ccons _ _ _ _ Ra Ra G1 G1' Aa E1)
        (cenv_cof_ccons _ _ _ _ Ra' Ra' G2 G2' Aa' E2) (HB0 a a' Ha0)). }
    split.
    + intros xi sigma. exact (IHAt _ _ _ _ _ _ _ (KG _ _ _ G1) (KG _ _ _ G1') (KG _ _ _ G2)
        (KG _ _ _ G2') (KE _ _ _ _ E1) (KE _ _ _ _ E2) (HA xi sigma)).
    + intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      assert (Aa : ccof a a) by (split; apply cle_refl).
      assert (Aa' : ccof a' a') by (split; apply cle_refl).
      pose proof (IHA _ _ _ _ _ _ _ (KG _ _ _ G1') (KG _ _ _ G1)
        (cenv_cof_sym _ _ (KE xi sigma _ _ E1)) Aa Aa' Ra Ra' Ha) as Ha0.
      exact (IHBt _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (KG _ _ _ G1))
        (cereg_ccons _ _ Ra (KG _ _ _ G1')) (cereg_ccons _ _ Ra' (KG _ _ _ G2))
        (cereg_ccons _ _ Ra' (KG _ _ _ G2'))
        (cenv_cof_ccons _ _ _ _ Ra Ra (KG _ _ _ G1) (KG _ _ _ G1') Aa (KE _ _ _ _ E1))
        (cenv_cof_ccons _ _ _ _ Ra' Ra' (KG _ _ _ G2) (KG _ _ _ G2') Aa' (KE _ _ _ _ E2))
        (HB xi sigma a a' Ha0)).
  - destruct H as (P & E0 & E0' & E1 & E1').
    (* An endpoint is related at either environment. *)
    assert (Q : forall t c d r, creg c -> creg d -> ccof c d ->
      cper A rho (dscons r delta) (cpapp c r) (ceval t rho delta) ->
      cper A rho' (dscons r delta) (cpapp d r) (ceval t rho' delta)).
    { intros t c0 d0' r R0 R1 C0 H0.
      exact (IHA _ _ _ _ _ _ _ G G' E (ccof_papp _ _ _ R0 R1 C0) (ccof_eval _ _ _ _ G G' E)
        (creg_papp _ _ R1) (creg_eval _ _ _ G') H0). }
    split; [| split; [apply (Q _ c); assumption | split; [apply (Q _ c'); assumption
      | split; [apply (Q _ c); assumption | apply (Q _ c'); assumption]]]].
    intros sigma r.
    exact (IHA _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      (cenv_cof_shift _ _ _ E)
      (ccof_papp _ _ _ (creg_shift _ _ Rc) (creg_shift _ _ Rd) (ccof_shift _ _ _ Hd))
      (ccof_papp _ _ _ (creg_shift _ _ Rc') (creg_shift _ _ Rd') (ccof_shift _ _ _ Hd'))
      (creg_papp _ _ (creg_shift _ _ Rd)) (creg_papp _ _ (creg_shift _ _ Rd')) (P sigma r)).
  - destruct H as (HS & H0 & H1 & Q0 & Q1).
    split; [| split; [| split; [| split]]].
    + intros sigma r. exact (IHAt _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
        (cereg_shift _ _ G2) (cereg_shift _ _ G2') (cenv_cof_shift _ _ _ E1)
        (cenv_cof_shift _ _ _ E2) (HS sigma r)).
    + exact (IHAt _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 H0).
    + exact (IHAt _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 H1).
    + exact (IHA _ _ _ _ _ _ _ G1 G1' E1 (ccof_eval _ _ _ _ G1 G1' E1)
        (ccof_eval _ _ _ _ G2 G2' E2) (creg_eval _ _ _ G1') (creg_eval _ _ _ G2') Q0).
    + exact (IHA _ _ _ _ _ _ _ G1 G1' E1 (ccof_eval _ _ _ _ G1 G1' E1)
        (ccof_eval _ _ _ _ G2 G2' E2) (creg_eval _ _ _ G1') (creg_eval _ _ _ G2') Q1).
Qed.

Corollary cper_cle A : cper_cle_at A.
Proof. apply cper_cteq_cle. Qed.

Corollary cteq_cle A : cteq_cle_at A.
Proof. apply cper_cteq_cle. Qed.
