(** Reflection at sums in C5's completeness model ([crefl_sum]): two
    computations that at each stage read the same neutral at a sum, or
    are related there, are related at the sum. At each renaming and
    stage they are then the same neutral, which reads no head, or the
    shifts of computations related at the shifted sum, and the neutral
    clause holds by NbeSumRel.v. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeReflectSigma.v
    (CartesianUniverses), its reflection at [Σ], whose header gives the
    sources. Departure: C4 has no sums. Reflection at a sum is lazy, as
    at [Σ], so a neutral there reads [RNe] and no injection.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbePerCof NbeRegularRead NbeRenSumId.
From Loquat.CartesianTarget Require Export NbeSumRel.

(** * Neutrals at sums *)

(** A neutral read at a stage is read by the shift to that stage at the
    identity stage. *)
Lemma cneut_shift_at c sigma m A rho delta e : creg c -> c m sigma = RNe A rho delta e ->
  cneut (comp_shift sigma c) e.
Proof.
  intros (_ & Hc) E.
  pose proof (rrel_req _ _ (Hc m _ _ (seq_sym _ _ (dcomp_id_l sigma)))) as Q; rewrite E in Q.
  destruct (req_ne_inv _ _ _ _ _ Q) as (rho' & delta' & Hd & _); exists m, A, rho', delta'; exact Hd.
Qed.

Lemma cneut_ren xi c e : cneut c e -> cneut (cren xi c) (tm_ren xi e).
Proof.
  intros (m & A & rho & delta & E); exists m, A, (fun n s => rd_ren xi (rho n s)), delta.
  unfold cren, vren; rewrite E; reflexivity.
Qed.

Lemma cneut_sum_shift_at c sigma m A B rho delta e : creg c -> c m sigma = RNe (TSum A B) rho delta e ->
  cneut_sum (comp_shift sigma c) e.
Proof.
  intros (_ & Hc) E.
  pose proof (rrel_req _ _ (Hc m _ _ (seq_sym _ _ (dcomp_id_l sigma)))) as Q; rewrite E in Q.
  destruct (req_ne_inv _ _ _ _ _ Q) as (rho' & delta' & Hd & _); exists m, A, B, rho', delta'; exact Hd.
Qed.

Lemma cneut_sum_ren xi c e : cneut_sum c e -> cneut_sum (cren xi c) (tm_ren xi e).
Proof.
  intros (m & A & B & rho & delta & E); exists m, A, B, (fun n s => rd_ren xi (rho n s)), delta.
  unfold cren, vren; rewrite E; reflexivity.
Qed.

(** A computation that reads a neutral reads no head, so the heads it
    reads persist. *)
Lemma cstab_cneut d e : cmono d -> cneut d e -> cstab d.
Proof.
  intros M N s; split; [| split].
  - intros X; destruct (cinl_cneut d M e X N).
  - intros X; destruct (cinr_cneut d M e X N).
  - intros cf X; destruct (cidp_cneut d M cf e X N).
Qed.

Section Sum.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c' : comp, U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** A computation that reads a neutral at a sum reads it, at the
    identity stage, as a neutral. *)
Lemma cneu_sum_cneut A B rho delta c sigma e : creg c ->
  cneu l U (TSum A B) rho delta c sigma e -> cneut_sum (comp_shift sigma c) e.
Proof.
  intros Rc N.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TSum A B) _ _) N) as (A1 & rho1 & delta1 & R1 & G1 & Hh & T1 & C1).
  destruct (teq_sum_head l U _ _ _ _ _ _ _ _ T1 Hh) as (A2 & B2 & ->).
  pose proof (rcof_trans _ _ _ C1 (rcof_reflect_sum _ _ _ _ _ (cereg_mono _ G1))) as C3.
  destruct (proj2 C3 0) as (m & L).
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho' & delta' & E & _).
  exact (cneut_sum_shift_at _ _ _ _ _ _ _ _ Rc E).
Qed.

(** The parts of a derivation of a shifted sum to itself relate, at the
    identity stage, what the premises at that stage relate. *)
Lemma sum_part_releq b A B rho delta A' B' rho' delta' (RA RB : (nat -> nat) -> stage -> crel)
  sigma (RX2 : (nat -> nat) -> stage -> crel) xi :
  cereg rho -> cereg rho' ->
  (forall b xi sigma,
     teq_ l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       (spart b A' B') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (spart b RA RB xi sigma)) ->
  (forall xi s,
     teq_ l U (spart b A B) (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))) (dcomp s (dcomp sigma delta))
       (spart b A B) (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))) (dcomp s (dcomp sigma delta))
       (RX2 xi s)) ->
  releq (RX2 xi dvar) (spart b RA RB xi sigma).
Proof.
  intros Gr Gr' DX DX2.
  pose proof (cereg_shift sigma _ Gr) as Gs.
  assert (G0 : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, Gs).
  assert (G1 : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho))))
    by (apply cereg_ren, cereg_shift, Gs).
  assert (DX3 : teq_ l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                  (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RX2 xi dvar)).
  { refine (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DX2 xi dvar) G1 G1) _ _ _ _ G0 G0 _ _ _ _);
      first [apply ceenv_ren, ceenv_shift_dvar, Gs | apply dcomp_id_l]. }
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg DX3 (cereg_mono _ G0) l U _ _ _ _ (DX b xi sigma)
           (cereg_mono _ (cereg_ren _ _ (cereg_shift _ _ Gr'))) (fun j _ _ => releq_refl _)).
Qed.

(** * Reflection at sums *)

Lemma crefl_sum A B rho delta A' B' rho' delta' (RA RB : (nat -> nat) -> stage -> crel) R :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma,
     teq_ l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RB xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall xi sigma, sum_at (RA xi sigma) (RB xi sigma)
       (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
    forall d xi sigma tau m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TSum A1 B1) rho1 delta1 e -> forall e', nterm e' ->
      RA xi (dcomp tau sigma) (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect A1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e') /\
      RB xi (dcomp tau sigma) (creflect B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect B1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e')) ->
  (forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma, crefl_at l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RB xi sigma)) ->
  crefl_at l U (TSum A B) rho delta R.
Proof.
  intros Gr Gr' DA DB HR FA FB c c' Rc Rc' H.
  assert (DX : forall b xi sigma,
    teq_ l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
      (spart b A' B') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (spart b RA RB xi sigma))
    by (intros [|] xi sigma; [apply DA | apply DB]).
  assert (FX : forall b xi sigma,
    crefl_at l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (spart b RA RB xi sigma))
    by (intros [|] xi sigma; [apply FA | apply FB]).
  apply HR; split; [exact Rc | split; [exact Rc' | split]].
  - (* The clause [sum_at] at each renaming and stage. *)
    intros xi sigma.
    assert (Rs : creg (cren xi (comp_shift sigma c))) by (apply creg_ren, creg_shift, Rc).
    assert (Rs' : creg (cren xi (comp_shift sigma c'))) by (apply creg_ren, creg_shift, Rc').
    destruct (H sigma) as [(e & _ & N & N') | (R2 & D2 & Q2)].
    + pose proof (cneut_sum_ren xi _ _ (cneu_sum_cneut _ _ _ _ _ _ _ Rc N)) as Ne.
      pose proof (cneut_sum_ren xi _ _ (cneu_sum_cneut _ _ _ _ _ _ _ Rc' N')) as Ne'.
      split; [exact (cstab_cneut _ _ (proj1 Rs) (cneut_sum_cneut _ _ Ne)) |
              split; [exact (cstab_cneut _ _ (proj1 Rs') (cneut_sum_cneut _ _ Ne')) |]].
      right; right; exists (tm_ren xi e); split; assumption.
    + destruct (teq_sum_inv l U _ _ _ _ _ _ _ _ _ D2) as (RA2 & RB2 & DA2 & DB2 & HR2).
      apply HR2 in Q2; destruct Q2 as (_ & _ & S2 & _).
      assert (EA : releq (RA2 xi dvar) (RA xi sigma))
        by exact (sum_part_releq true _ _ _ _ _ _ _ _ RA RB sigma RA2 xi Gr Gr' DX DA2).
      assert (EB : releq (RB2 xi dvar) (RB xi sigma))
        by exact (sum_part_releq false _ _ _ _ _ _ _ _ RA RB sigma RB2 xi Gr Gr' DX DB2).
      pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
      pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr')) as Gx'.
      refine (sum_at_ext _ _ _ _ _ _ (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA xi sigma) Gx Gx'))
                (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB xi sigma) Gx Gx'))
                (sum_at_mono _ _ _ _ _ _ EA EB (S2 xi dvar)) _ _ Rs Rs');
        apply comp_eq_ren, comp_eq_shift_dvar, creg_shift; assumption.
  - (* The neutral clause. *)
    intros dd xi sigma tau m A1 B1 rho1 delta1 e Hdd E e' He.
    assert (Rdd : creg dd) by (destruct Hdd as [-> | ->]; assumption).
    destruct (H sigma) as [(e0 & _ & N & N') | (R2 & D2 & Q2)].
    + assert (Nd : cneu l U (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta) dd sigma e0)
        by (destruct Hdd as [-> | ->]; assumption).
      split;
        [exact (sum_clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DX FX
                  true _ _ _ _ _ _ _ _ _ _ _ _ Rdd Nd E He)
        | exact (sum_clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DX FX
                  false _ _ _ _ _ _ _ _ _ _ _ _ Rdd Nd E He)].
    + pose proof (cereg_mono _ (cereg_shift sigma _ Gr)) as Ms.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms) as (_ & Sy2 & Tr2).
      assert (Qd : R2 (comp_shift sigma dd) (comp_shift sigma dd))
        by (destruct Hdd as [-> | ->]; [exact (Tr2 _ _ _ Q2 (Sy2 _ _ Q2)) | exact (Tr2 _ _ _ (Sy2 _ _ Q2) Q2)]).
      split;
        [exact (sum_clause_rcof l U U_creg U_ext U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DX true _ _ _ _ _ _ _ _ _ _ _ _ _
                  Rdd (creg_shift _ _ Rdd) D2 Qd (rcof_shift_id _ _ Rdd) E He)
        | exact (sum_clause_rcof l U U_creg U_ext U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DX false _ _ _ _ _ _ _ _ _ _ _ _ _
                  Rdd (creg_shift _ _ Rdd) D2 Qd (rcof_shift_id _ _ Rdd) E He)].
Qed.

End Sum.

(** * Examples *)

(** Reflection at a sum reads, with one unit of fuel, as the neutral at
    that closure. *)
Example reflect_sum_one rho delta e :
  reflect 1 (TSum TBool TNat) rho delta e = RNe (TSum TBool TNat) rho delta e.
Proof. reflexivity. Qed.
