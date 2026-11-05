(** Derivations moved to an abstraction in C4's completeness model
    (C4's Norm, part (n3d8g6c2), docs/plans/c4-norm.md): a derivation
    of [teq l] moves, with the same relation, from a type closure to
    one with the same type formers and cofibrations whose term parts
    compute cofinally with the type's, at the environments and stages
    at which the clauses of [teq_] read them ([cabs]). A composition at
    a code composes at the abstraction of the code's decoding
    (Evaluation.v's [vcom_el], Abstraction.v), whose slots compute so,
    and the Kan predicate at decodings reads its derivations there by
    this theorem.

    Source: Written here, following C4's [teq_cof] (NbePerCof.v), by
    induction on [teq_]: at decodings by [teq_el_cof] (NbeElCof.v); at
    Σ, path and Glue types, whose relations read the left side's
    reflections, endpoints and [unglue]s, by the clause rebuilt at the
    moved closure, whose relation is the original's by [teq_irrel_l]
    (NbePerTrans.v), the right side being the same. C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeElCof, CartesianUniverses.NbePerTrans,
    CartesianUniverses.NbePerLeft, CartesianUniverses.NbePerLift,
    CartesianUniverses.NbePerLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeElCof.
From Loquat.CartesianUniverses Require Import NbePerTrans NbePerLeft NbePerLift NbePerLaws.
Import ListNotations.

(** * The relation *)

(** [cabs X B E ρ δ]: [X] under [E] has the type formers and the
    cofibrations of [B] under [ρ], at the stage [δ] for both, and term
    parts computing cofinally with [B]'s, at the environments and
    stages at which the clauses of [teq_] read the parts: under every
    renaming and shift of the environments and a regular argument for
    a family, along a path type's line, and under the shifts of a Glue
    type's parts. *)
Fixpoint cabs (X B : ty) (E rho : cenv) (delta : stage) {struct B} : Prop :=
  match X, B with
  | TBool, TBool | TS1, TS1 => True
  | TU j, TU j' => j = j'
  | TPi X1 X2, TPi B1 B2 =>
      (forall xi sigma, cabs X1 B1 (cenv_ren xi (cenv_shift sigma E))
                          (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
      (forall xi sigma a, creg a -> cabs X2 B2 (ccons a (cenv_ren xi (cenv_shift sigma E)))
                            (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta))
  | TSigma X1 X2, TSigma B1 B2 =>
      cabs X1 B1 E rho delta /\ (forall a, creg a -> cabs X2 B2 (ccons a E) (ccons a rho) delta) /\
      (forall xi sigma, cabs X1 B1 (cenv_ren xi (cenv_shift sigma E))
                          (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
      (forall xi sigma a, creg a -> cabs X2 B2 (ccons a (cenv_ren xi (cenv_shift sigma E)))
                            (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta))
  | TPath X1 x0 x1, TPath B1 b0 b1 =>
      (forall sigma r, cabs X1 B1 (cenv_shift sigma E) (cenv_shift sigma rho)
                         (dscons r (dcomp sigma delta))) /\
      cabs X1 B1 E rho (dscons d0 delta) /\ cabs X1 B1 E rho (dscons d1 delta) /\
      ccof (ceval x0 E delta) (ceval b0 rho delta) /\ ccof (ceval x1 E delta) (ceval b1 rho delta)
  | TGlue a X1 g X2, TGlue a' B1 f B2 =>
      a = a' /\ cabs X1 B1 E rho delta /\ cabs X2 B2 E rho delta /\
      (forall sigma, cabs X1 B1 (cenv_shift sigma E) (cenv_shift sigma rho) (dcomp sigma delta)) /\
      (forall sigma s, cabs X1 B1 (cenv_shift s (cenv_shift sigma E)) (cenv_shift s (cenv_shift sigma rho))
                         (dcomp s (dcomp sigma delta))) /\
      (forall sigma, cabs X2 B2 (cenv_shift sigma E) (cenv_shift sigma rho) (dcomp sigma delta)) /\
      ccof (ceval g E delta) (ceval f rho delta) /\
      (forall sigma, ccof (ceval g (cenv_shift sigma E) (dcomp sigma delta))
                       (ceval f (cenv_shift sigma rho) (dcomp sigma delta)))
  | TEl x, TEl t => ccof (ceval x E delta) (ceval t rho delta)
  | _, _ => False
  end.

(** A closure related to one at its head is at its head. *)
Lemma lhead_cabs X B E rho delta : cabs X B E rho delta -> lhead B rho delta -> lhead X E delta.
Proof.
  destruct X, B; cbn [cabs lhead]; try tauto.
  - intros (-> & _); tauto.
  - intros [Ft _] H A1 d1 Hc; destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _); exact (H _ _ Hc2).
Qed.

(** * The move *)

Theorem teq_abs l B rho delta A' rho' delta' R :
  teq l B rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  forall X E, cereg E -> cabs X B E rho delta -> teq l X E delta A' rho' delta' R.
Proof.
  unfold teq; intros D.
  assert (Ucr : forall j, j < l -> forall c c', uels l j c c' -> creg c /\ creg c')
    by (intros j _; apply uels_creg).
  assert (Uex : forall j, j < l -> cext (uels l j)) by (intros j Hj; exact (proj2 (uels_laws _ _ Hj))).
  assert (Upe : forall j, j < l -> per (uels l j)) by (intros j Hj; exact (proj1 (uels_laws _ _ Hj))).
  assert (Ucf : forall j, j < l -> ccofx (uels l j)) by (intros j Hj; exact (uels_cof _ _ Hj)).
  (* The relation of a rebuilt clause is the original's: the right side is the same. *)
  assert (Irr : forall B rho X E delta Y rY dY R RX, cereg rho -> cereg E -> cereg rY ->
            teq_ l (uels l) B rho delta Y rY dY R -> teq_ l (uels l) X E delta Y rY dY RX ->
            teq_ l (uels l) X E delta Y rY dY R).
  { intros B0 r0 X0 E0 d0' Y rY dY R0 RX G0 GE0 GY D0 DX.
    apply (teq_releq _ _ _ _ _ _ _ _ _ DX).
    exact (teq_irrel_l l (uels l) Ucr Upe _ _ _ _ _ _ _ _ _ _ _
             (cereg_mono _ G0) (cereg_mono _ GE0) (cereg_mono _ GY) D0 DX). }
  induction D; intros Gr Gr' X E GE HX.
  - (* bool *)
    destruct X; cbn [cabs] in HX; try contradiction; apply teq_bool, H.
  - (* the circle *)
    destruct X; cbn [cabs] in HX; try contradiction; apply teq_s1, H.
  - (* the universes *)
    destruct X; cbn [cabs] in HX; try contradiction; subst; apply teq_univ; assumption.
  - (* Π *)
    destruct X as [| X1 X2 | | | | | |]; cbn [cabs] in HX; try contradiction.
    destruct HX as (HX1 & HX2).
    apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [| | exact H3].
    + intros xi sigma; apply H0; [reg | reg | reg | apply HX1].
    + intros xi sigma a a' Ha.
      destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ (H xi sigma) Ha) as [Ca Ca'].
      apply H2; [exact Ha | reg | reg | reg | apply HX2, Ca].
  - (* Σ, whose relation reads the reflections at the left family *)
    destruct X as [| | X1 X2 | | | | |]; cbn [cabs] in HX; try contradiction.
    destruct HX as (HXa & HXb & HXc & HXd).
    refine (Irr (TSigma A B) rho _ E delta _ _ _ R _ Gr GE Gr' _ _).
    + apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB); assumption.
    + apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB); [| | | | | apply releq_refl].
      * apply IHD; [exact Gr | exact Gr' | exact GE | exact HXa].
      * intros a a' Ha; destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ D Ha) as [Ca Ca'].
        apply H0; [exact Ha | reg | reg | reg | apply HXb, Ca].
      * intros xi sigma; apply H2; [reg | reg | reg | apply HXc].
      * intros xi sigma a a' Ha; destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ (H1 xi sigma) Ha) as [Ca Ca'].
        apply H4; [exact Ha | reg | reg | reg | apply HXd, Ca].
      * intros xi sigma a a' Ha e' He.
        destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ (H1 xi sigma) Ha) as [Ca Ca'].
        apply (creflect_rel_lvl l); [reg | reg | exact He |].
        apply H4; [exact Ha | reg | reg | reg | apply HXd, Ca].
  - (* path types, whose relation reads the left endpoints *)
    destruct X as [| | | X1 x0 x1 | | | |]; cbn [cabs] in HX; try contradiction.
    destruct HX as (HXa & HXb & HXc & C0 & C1).
    refine (Irr (TPath A a0 a1) rho _ E delta _ _ _ R _ Gr GE Gr' _ _).
    + apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1); assumption.
    + apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1); [| | | | | apply releq_refl].
      * intros sigma r; apply H0; [reg | reg | reg | apply HXa].
      * apply IHD1; [exact Gr | exact Gr' | exact GE | exact HXb].
      * apply IHD2; [exact Gr | exact Gr' | exact GE | exact HXc].
      * exact (proj2 (teq_cof l (uels l) Ucr Uex Ucf _ _ _ _ _ _ _ D1 Gr Gr') _ _ _ _ H1
                 (ccof_sym _ _ C0) (ccof_refl _) (creg_eval _ _ _ GE) (creg_eval _ _ _ Gr')).
      * exact (proj2 (teq_cof l (uels l) Ucr Uex Ucf _ _ _ _ _ _ _ D2 Gr Gr') _ _ _ _ H2
                 (ccof_sym _ _ C1) (ccof_refl _) (creg_eval _ _ _ GE) (creg_eval _ _ _ Gr')).
  - (* Glue types off their cofibrations, whose relation reads the left [unglue]s *)
    destruct X as [| | | | aX X1 g X2 | | |]; cbn [cabs] in HX; try contradiction.
    destruct HX as (-> & HX1 & HX2 & HX3 & HX4 & HX5 & Cg & Cgs).
    pose proof (proj2 (teq_cof l (uels l) Ucr Uex Ucf _ _ _ _ _ _ _ D Gr Gr')) as K0.
    assert (KB : forall sigma, ccofx (RB sigma)).
    { intros sigma; exact (proj2 (teq_cof l (uels l) Ucr Uex Ucf _ _ _ _ _ _ _ (H2 sigma)
                                    (cereg_shift _ _ Gr) (cereg_shift _ _ Gr'))). }
    assert (U0 : forall c, creg c -> ccof (cunglue a E delta (ceval g E delta) c)
                                       (cunglue a rho delta (ceval f rho delta) c)).
    { intros c Rc; apply ccof_unglue;
        [apply creg_eval, GE | apply creg_eval, Gr | exact Rc | exact Rc | exact Cg | apply ccof_refl]. }
    assert (Us : forall sigma c, creg c ->
      ccof (cunglue a (cenv_shift sigma E) (dcomp sigma delta) (ceval g (cenv_shift sigma E) (dcomp sigma delta)) c)
        (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
           (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)).
    { intros sigma c Rc; apply ccof_unglue;
        [apply creg_eval; reg | apply creg_eval; reg | exact Rc | exact Rc | apply Cgs | apply ccof_refl]. }
    refine (Irr (TGlue a T f B) rho _ E delta _ _ _ R _ Gr GE Gr' _ _).
    + apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2); assumption.
    + apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2);
        [exact H | exact H0 | exact H1 | | | | | | | | | | apply releq_refl].
      * apply IHD; [exact Gr | exact Gr' | exact GE | exact HX2].
      * intros sigma; apply H3; [reg | reg | reg | apply HX5].
      * intros sigma Hd; apply H5; [exact Hd | reg | reg | reg | apply HX3].
      * intros sigma s0 Hd; apply H7; [exact Hd | reg | reg | reg | apply HX4].
      * intros sigma Hd x x' Hx.
        destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ (H4 sigma Hd) Hx) as [Rx Rx'].
        refine (KB sigma _ _ _ _ (H8 sigma Hd x x' Hx) _ (ccof_refl _) _ _).
        -- apply ccof_app; [apply creg_fst, creg_eval; reg | apply creg_fst, creg_eval; reg
                           | exact Rx | exact Rx | | apply ccof_refl].
           apply ccof_fst; [apply creg_eval; reg | apply creg_eval; reg | apply ccof_sym, Cgs].
        -- apply creg_app; [apply creg_fst, creg_eval; reg | exact Rx].
        -- apply creg_app; [apply creg_fst, creg_eval; reg | exact Rx'].
      * intros c c' Rc Rc' Hcc Ht.
        refine (K0 _ _ _ _ (H9 c c' Rc Rc' (K0 _ _ _ _ Hcc (U0 c Rc) (U0 c' Rc') _ _) Ht)
                  (ccof_sym _ _ (U0 c Rc)) (ccof_refl _) _ _);
          apply creg_unglue; first [apply creg_eval; reg | assumption].
      * intros c c' Rc Rc' Hcc Ht.
        refine (K0 _ _ _ _ (H10 c c' Rc Rc' Hcc Ht) (ccof_sym _ _ (U0 c Rc)) (ccof_refl _) _ _);
          apply creg_unglue; first [apply creg_eval; reg | assumption].
      * intros sigma c c' Hd Rc Rc' Hcc Ht.
        refine (KB sigma _ _ _ _ (H11 sigma c c' Hd Rc Rc'
                  (KB sigma _ _ _ _ Hcc (Us sigma c Rc) (Us sigma c' Rc') _ _) Ht)
                  (ccof_sym _ _ (Us sigma c Rc)) (ccof_refl _) _ _);
          apply creg_unglue; first [apply creg_eval; reg | assumption].
      * intros sigma c c' Hd Rc Rc' Hcc Ht.
        refine (KB sigma _ _ _ _ (H12 sigma c c' Hd Rc Rc' Hcc Ht) (ccof_sym _ _ (Us sigma c Rc))
                  (ccof_refl _) _ _);
          apply creg_unglue; first [apply creg_eval; reg | assumption].
  - (* a Glue type on its cofibration on the left *)
    destruct X as [| | | | aX X1 g X2 | | |]; cbn [cabs] in HX; try contradiction.
    destruct HX as (-> & HX1 & _).
    apply teq_glue_l; [exact H | apply IHD; [exact Gr | exact Gr' | exact GE | exact HX1]].
  - (* a Glue type on its cofibration on the right *)
    apply teq_glue_r; [exact (lhead_cabs _ _ _ _ _ HX H) | exact H0 |].
    apply IHD; [exact Gr | exact Gr' | exact GE | exact HX].
  - (* a code on the left *)
    destruct X as [| | | | | | | x]; cbn [cabs] in HX; try contradiction.
    apply (teq_el_cof l (uels l) Ucr Uex Ucf t rho delta _ _ _ R); [| exact Gr | exact Gr' | exact GE | exact HX].
    apply (teq_el_l _ _ _ _ _ _ _ _ Rn); assumption.
  - (* a code on the right *)
    apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact (lhead_cabs _ _ _ _ _ HX H) | exact H0 | | exact H3 | exact H5].
    intros A1 d1 Hc; apply H2; [exact Hc | exact Gr | reg | exact GE | exact HX].
  - (* neutral codes *)
    destruct X as [| | | | | | | x]; cbn [cabs] in HX; try contradiction.
    apply (teq_el_cof l (uels l) Ucr Uex Ucf t rho delta _ _ _ R); [| exact Gr | exact Gr' | exact GE | exact HX].
    apply (teq_ne _ _ _ _ _ _ _ _ Rs _ Rq Rq'); assumption.
Qed.
