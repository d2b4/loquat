(** C1c's relation [cper] of computations (NbePer.v) respects the
    cofinal order of Computations.v: at regular environments, it
    relates computations, under environments, each below some fuel of
    the other and the other below it, as it relates the originals.
    Regular computations are monotone in the fuel (NbePer.v), so that
    application, whose argument is read at the function's fuel,
    preserves the order.

    Source: Written here, following C1c's NbePerExt.v, whose [cper_ext]
    this restates for the cofinal order in place of pointwise equality.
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

Lemma ccof_sym c d : ccof c d -> ccof d c.
Proof. intros []; split; assumption. Qed.

Lemma cenv_cof_sym rho rho' : cenv_cof rho rho' -> cenv_cof rho' rho.
Proof. intros []; split; assumption. Qed.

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

(** * The relation respects cofinal equivalence *)

Theorem cper_cle A : forall rho rho' delta c c' d d',
  cereg rho -> cereg rho' -> cenv_cof rho rho' -> ccof c d -> ccof c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho' delta d d'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros rho rho' delta c c' d d' G G' E Hd Hd' Rd Rd' (Rc & Rc' & H);
    (split; [exact Rd | split; [exact Rd' |]]).
  - intros sigma. destruct (H sigma) as (t & H1 & H2).
    exists t; split; [eapply cnf_cle; [apply Rd | apply Hd | exact H1]
      | eapply cnf_cle; [apply Rd' | apply Hd' | exact H2]].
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
  - destruct H as (H1 & H2). split.
    + exact (IHA _ _ _ _ _ _ _ G G' E (ccof_fst _ _ Hd) (ccof_fst _ _ Hd')
        (creg_fst _ Rd) (creg_fst _ Rd') H1).
    + apply (IHB _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) G)
        (cereg_ccons _ _ (creg_fst _ Rd) G')
        (cenv_cof_ccons _ _ _ _ (creg_fst _ Rc) (creg_fst _ Rd) G G' (ccof_fst _ _ Hd) E)
        (ccof_snd _ _ Hd) (ccof_snd _ _ Hd') (creg_snd _ Rd) (creg_snd _ Rd') H2).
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
Qed.
