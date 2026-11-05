(** A code line's derivations read at its points in C4's completeness
    model (C4's Norm, part (n3d8g6c4a), docs/plans/c4-norm.md): where
    a code line reads a code at the identity stage, a derivation of
    [teq] at its decoding, read at a later stage, moves to the
    decoding of that code shifted to the stage, with the same right
    side ([teq_el_point]). A composition at [TEl c] composes at the
    abstraction of the code the line reads at the identity stage
    (Evaluation.v's [vcom_el]), while the line's derivations read, at
    each point, the code the line reads there; the coherence premise
    of [teq_el_l], inverted here at the line's own derivation as
    NbePerUnfold.v's [teq_el_l_inv] inverts its second, relates the
    two, and where the line reads a neutral code at that point, its
    last premise does. A derivation whose left side is a decoding reads, at the
    identity stage, a code or a neutral code ([teq_el_code_ne]), so a
    composition at a decoding is read by cases on the code line
    (NbeKanElLeft.v, part (n3d8g6c4d2)).

    Source: Written here, following C4's [teq_el_l_inv]
    (NbePerUnfold.v), with C4's symmetry and transitivity of [teq]
    (NbePerSym.v, NbePerLaws.v) and its moves along cofinal and equal
    environments (NbePerCof.v, NbeShiftCodes.v), and, for
    [teq_el_code_ne], the induction on [teq_] of C4's [teq_el_cof]
    (NbeElCof.v); C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAbsMove, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.NbePerSym, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbePerLift, CartesianUniverses.NbeUnatStages,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeAgree, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeAbsMove.
From Loquat.CartesianUniverses Require Import NbePerUnfold NbePerSym NbePerLaws NbePerLift NbeUnatStages
  NbeShiftCodes NbeShiftLaws NbeAgree.
Import ListNotations.

(** * The coherence premise *)

(** A derivation whose left side is a decoding [TEl t], where [t]
    reads a code at the identity stage, reads at every stage a code
    related to the shift of the first, or a neutral code, where [TEl t]
    is related to that shift. *)
Lemma teq_el_l_coh l U t rho delta A1 delta1 Y rho' delta' R :
  cenv_mono rho -> ccode (ceval t rho delta) dvar A1 delta1 ->
  teq_ l U (TEl t) rho delta Y rho' delta' R ->
  ccodes (ceval t rho delta) /\
  (forall sigma A2 delta2, ccode (ceval t rho delta) sigma A2 delta2 ->
     exists R', teq_ l U A2 (ccode_env (ceval t rho delta) sigma) delta2
       A1 (cenv_shift sigma (ccode_env (ceval t rho delta) dvar)) (dcomp sigma delta1) R') /\
  (forall sigma e, ccne (ceval t rho delta) sigma e ->
     exists R', teq_ l U (TEl t) (cenv_shift sigma rho) (dcomp sigma delta)
       A1 (cenv_shift sigma (ccode_env (ceval t rho delta) dvar)) (dcomp sigma delta1) R').
Proof.
  intros Hr Hc H; inversion H; subst.
  all: try (match goal with Hl : lhead (TEl _) _ _ |- _ => destruct (Hl _ _ Hc) end).
  - split; [assumption | split].
    + intros sigma A2 d2 Hc2; exists (Rn sigma); auto.
    + intros sigma e He; exists (Rn sigma); eauto.
  - destruct H1 as (e & ? & He & _). destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He Hc).
Qed.

(** * Derivations at the points of a code line *)

(** A derivation at the decoding of a code line read at the stage
    [θ] moves to the code the line reads at the identity stage,
    shifted by [θ], given a derivation of the line itself. *)
Theorem teq_el_point l c E D A1 delta1 Y0 rho0 delta0 R0 theta Y rhoY deltaY R :
  cereg E -> cereg rhoY -> ccode (ceval c E D) dvar A1 delta1 ->
  teq l (TEl c) E D Y0 rho0 delta0 R0 ->
  teq l (TEl c) (cenv_shift theta E) (dcomp theta D) Y rhoY deltaY R ->
  exists R', teq l A1 (cenv_shift theta (ccode_env (ceval c E D) dvar)) (dcomp theta delta1)
               Y rhoY deltaY R'.
Proof.
  intros GE GY Hc D0 Dt.
  assert (Ucr : forall j, j < l -> forall c c', uels l j c c' -> creg c /\ creg c')
    by (intros j _; apply uels_creg).
  assert (Uex : forall j, j < l -> cext (uels l j)) by (intros j Hj; exact (proj2 (uels_laws _ _ Hj))).
  assert (Upe : forall j, j < l -> per (uels l j)) by (intros j Hj; exact (proj1 (uels_laws _ _ Hj))).
  assert (Ucf : forall j, j < l -> ccofx (uels l j)) by (intros j Hj; exact (uels_cof _ _ Hj)).
  set (k := ceval c E D) in *.
  assert (Gk : creg k) by (apply creg_eval, GE).
  destruct (teq_el_l_coh _ _ _ _ _ _ _ _ _ _ _ (cereg_mono _ GE) Hc D0) as (Codes & Coh & Ne).
  assert (G1 : cereg (cenv_shift theta (ccode_env k dvar))) by reg.
  destruct (proj2 Codes theta) as [(A2 & d2 & Hc2) | (x & Hx)].
  2: { (* A neutral code at [θ]: the clause's last premise there. *)
    destruct (Ne _ _ Hx) as (R' & DN).
    destruct (teq_sym l (uels l) Ucr Upe _ _ _ _ _ _ _ DN (cereg_mono _ (cereg_shift _ _ GE)) (cereg_mono _ G1))
      as [DN' _].
    exists R'; exact (teq_trans_lvl l _ _ _ _ _ _ _ DN' (cereg_mono _ G1) (cereg_mono _ (cereg_shift _ _ GE))
                        _ _ _ _ Dt (cereg_mono _ GY)). }
  destruct (Coh _ _ _ Hc2) as (R' & DC).
  (* The line read at [θ] is the shift of [k]. *)
  pose proof (comp_eq_shift_eval theta c E D GE) as EQ; fold k in EQ.
  destruct (ccode_id_shift k theta A2 d2 Gk Hc2) as (d3 & Hc3 & S3).
  destruct (ccode_cle _ _ _ _ _ (proj1 (ccof_comp_eq _ _ EQ)) Hc3) as (d4 & Hc4 & S4).
  pose proof (teq_el_l_inv l (uels l) _ _ _ _ _ _ _ _ _ (cereg_mono _ (cereg_shift _ _ GE)) Hc4 Dt) as DY.
  (* Its decoding moves to the code [k] reads at [θ]. *)
  assert (DY' : teq l A2 (ccode_env k theta) d2 Y rhoY deltaY R).
  { unfold teq.
    pose proof (proj1 (teq_cof l (uels l) Ucr Uex Ucf _ _ _ _ _ _ _ DY ltac:(reg) GY)) as K.
    specialize (K (ccode_env (comp_shift theta k) dvar) rhoY ltac:(reg) GY
                  (cenv_cof_code _ _ _ (ccof_sym _ _ (ccof_comp_eq _ _ EQ))) (cenv_cof_refl _)).
    apply (teq_mv l (uels l) Ucr Uex _ _ _ _ _ _ _ _ _ _ _ K);
      [reg | exact GY | reg | exact GY | | | apply ceenv_refl | apply seq_refl].
    - refine (ceenv_code_seq k (dcomp dvar theta) theta Gk _).
      intros i; unfold dcomp; destruct (theta i); reflexivity.
    - exact (seq_sym _ _ (seq_trans _ _ _ S3 S4)). }
  assert (G2 : cereg (ccode_env k theta)) by reg.
  destruct (teq_sym l (uels l) Ucr Upe _ _ _ _ _ _ _ DC (cereg_mono _ G2) (cereg_mono _ G1)) as [DC' _].
  exists R'; exact (teq_trans_lvl l _ _ _ _ _ _ _ DC' (cereg_mono _ G1) (cereg_mono _ G2)
                      _ _ _ _ DY' (cereg_mono _ GY)).
Qed.

(** * Codes and neutral codes *)

(** A derivation with a decoding on the left reads, at the identity
    stage, a code or a neutral code. *)
Lemma teq_el_code_ne l U t rho delta A' rho' delta' R :
  teq_ l U (TEl t) rho delta A' rho' delta' R ->
  (exists A1 d1, ccode (ceval t rho delta) dvar A1 d1) \/ (exists e, ccne (ceval t rho delta) dvar e).
Proof.
  intros D; remember (TEl t) as X eqn:HX; revert t HX.
  induction D; intros t0 HX; try discriminate HX.
  - exact (IHD t0 HX).
  - injection HX as <-; left; exact (proj1 H).
  - destruct (proj1 H0) as (A1 & d1 & Hc); exact (H2 _ _ Hc t0 HX).
  - injection HX as <-; right; destruct H as (e & _ & He & _); exists e; exact He.
Qed.
