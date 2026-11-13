(** Derivations moved to an abstraction in C5's completeness model: a
    derivation of [teq l] moves, with the same relation, from a type
    closure to one with the same type formers and cofibrations whose
    term parts compute cofinally with the type's, at the environments
    and stages at which the clauses of [teq_] read them ([cabs]). A
    composition at a code composes at the abstraction of the code's
    decoding (Evaluation.v's [vcom_el], Abstraction.v), whose slots
    compute so, and the Kan predicate at decodings reads its
    derivations there by this theorem. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeAbsMove.v
    (CartesianUniverses), whose header gives the sources. Departures:
    [cabs] has clauses at C5's natural numbers, empty and unit types,
    which read no environment; at sums, both summands under every
    renaming and shift; and at identity types, the line there and
    under a further shift, and endpoints computing cofinally there, so
    that the path type the relation reads moves by [amov_path] at the
    line weakened by a dimension ([amov_dshift], NbeAbsKripke.v); the
    moves are NbeAbsCongSumId.v's.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeAbsEquiv NbeAbsCongSumId.
Import ListNotations.

(** * The relation *)

(** [cabs X B E ρ δ]: [X] under [E] has the type formers and the
    cofibrations of [B] under [ρ], at the stage [δ] for both, and term
    parts computing cofinally with [B]'s, at the environments and
    stages at which the clauses of [teq_] read the parts: under every
    renaming and shift of the environments and a regular argument for
    a family, along a path type's line, and under the shifts of a Glue
    type's parts, and under every renaming of those shifts, at which
    the derivation from the type of its equivalences reads them. *)
Fixpoint cabs (X B : ty) (E rho : cenv) (delta : stage) {struct B} : Prop :=
  match X, B with
  | TBool, TBool | TS1, TS1 | TNat, TNat | TEmpty, TEmpty | TUnit, TUnit => True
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
                       (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) /\
      (forall sigma xi s, cabs X1 B1 (cenv_ren xi (cenv_shift s (cenv_shift sigma E)))
                            (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))) (dcomp s (dcomp sigma delta))) /\
      (forall sigma xi s, cabs X2 B2 (cenv_ren xi (cenv_shift s (cenv_shift sigma E)))
                            (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))) (dcomp s (dcomp sigma delta)))
  | TEl x, TEl t => ccof (ceval x E delta) (ceval t rho delta)
  | TSum X1 X2, TSum B1 B2 =>
      (forall xi sigma, cabs X1 B1 (cenv_ren xi (cenv_shift sigma E))
                          (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
      (forall xi sigma, cabs X2 B2 (cenv_ren xi (cenv_shift sigma E))
                          (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
  | TId X1 x0 x1, TId B1 b0 b1 =>
      (forall xi sigma, cabs X1 B1 (cenv_ren xi (cenv_shift sigma E))
                          (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
      (forall xi sigma s, cabs X1 B1 (cenv_shift s (cenv_ren xi (cenv_shift sigma E)))
                            (cenv_shift s (cenv_ren xi (cenv_shift sigma rho))) (dcomp s (dcomp sigma delta))) /\
      (forall xi sigma, ccof (ceval x0 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta))
                          (ceval b0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))) /\
      (forall xi sigma, ccof (ceval x1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta))
                          (ceval b1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)))
  | _, _ => False
  end.

(** * The move *)

(** A closure related to one moves its derivations there, along the
    type, former by former (NbeAbsCong.v). *)
Theorem cabs_amov l B : forall X E rho delta, cereg E -> cereg rho -> cabs X B E rho delta ->
  amov l X E delta B rho delta.
Proof.
  induction B as [| B1 IH1 B2 IH2 | B1 IH1 B2 IH2 | B1 IH1 b0 b1 | a T IHT f B IHB | | j | t | | |
                  | B1 IH1 B2 IH2 | B1 IH1 b0 b1];
    intros X E rho delta GE Gr HX.
  - destruct X; cbn [cabs] in HX; try contradiction; apply amov_const; exact I.
  - destruct X as [ | X1 X2 |  |  |  |  |  |  |  |  |  |  | ]; cbn [cabs] in HX; try contradiction.
    destruct HX as (HX1 & HX2).
    apply amov_pi; [exact GE | exact Gr | |].
    + intros xi sigma; apply IH1; [reg | reg | apply HX1].
    + intros xi sigma a Ha; apply IH2; [reg | reg | apply HX2, Ha].
  - destruct X as [ |  | X1 X2 |  |  |  |  |  |  |  |  |  | ]; cbn [cabs] in HX; try contradiction.
    destruct HX as (HXa & HXb & HXc & HXd).
    apply amov_sigma; [exact GE | exact Gr | apply IH1; assumption | | |].
    + intros a Ha; apply IH2; [reg | reg | apply HXb, Ha].
    + intros xi sigma; apply IH1; [reg | reg | apply HXc].
    + intros xi sigma a Ha; apply IH2; [reg | reg | apply HXd, Ha].
  - destruct X as [ |  |  | X1 x0 x1 |  |  |  |  |  |  |  |  | ]; cbn [cabs] in HX; try contradiction.
    destruct HX as (HXa & HXb & HXc & C0 & C1).
    apply amov_path; [exact GE | exact Gr | | apply IH1; assumption | apply IH1; assumption
                     | exact C0 | exact C1].
    intros sigma r; apply IH1; [reg | reg | apply HXa].
  - destruct X as [ |  |  |  | aX X1 g X2 |  |  |  |  |  |  |  | ]; cbn [cabs] in HX; try contradiction.
    destruct HX as (-> & HX1 & HX2 & HX3 & HX4 & HX5 & Cg & Cgs & HX6 & HX7).
    apply amov_glue; [exact GE | exact Gr | apply IHT; assumption | apply IHB; assumption | | | | exact Cg
                     | exact Cgs |].
    + intros sigma; apply IHT; [reg | reg | apply HX3].
    + intros sigma s; apply IHT; [reg | reg | apply HX4].
    + intros sigma; apply IHB; [reg | reg | apply HX5].
    + intros sigma; apply amov_equiv; [reg | reg | split | split].
      * apply IHT; [reg | reg | apply HX3].
      * intros xi s; apply IHT; [reg | reg | apply HX6].
      * apply IHB; [reg | reg | apply HX5].
      * intros xi s; apply IHB; [reg | reg | apply HX7].
  - destruct X; cbn [cabs] in HX; try contradiction; apply amov_const; exact I.
  - destruct X; cbn [cabs] in HX; try contradiction; subst; apply amov_const; exact I.
  - destruct X as [ |  |  |  |  |  |  | x |  |  |  |  | ]; cbn [cabs] in HX; try contradiction.
    apply amov_el; assumption.
  - destruct X; cbn [cabs] in HX; try contradiction; apply amov_const; exact I.
  - destruct X; cbn [cabs] in HX; try contradiction; apply amov_const; exact I.
  - destruct X; cbn [cabs] in HX; try contradiction; apply amov_const; exact I.
  - destruct X as [ |  |  |  |  |  |  |  |  |  |  | X1 X2 | ]; cbn [cabs] in HX; try contradiction.
    destruct HX as (HXa & HXb).
    apply amov_sum; [exact GE | exact Gr | |].
    + intros xi sigma; apply IH1; [reg | reg | apply HXa].
    + intros xi sigma; apply IH2; [reg | reg | apply HXb].
  - destruct X as [ |  |  |  |  |  |  |  |  |  |  |  | X1 x0 x1]; cbn [cabs] in HX; try contradiction.
    destruct HX as (HXa & HXs & C0 & C1).
    apply amov_ident; [exact GE | exact Gr | | | exact C0 | exact C1].
    + intros xi sigma; apply IH1; [reg | reg | apply HXa].
    + intros xi sigma; apply amov_path; [reg | reg | | | | apply C0 | apply C1].
      * intros s r; apply amov_dshift; [reg | reg |]; apply IH1; [reg | reg | apply HXs].
      * apply amov_dshift; [reg | reg |]; apply IH1; [reg | reg | apply HXa].
      * apply amov_dshift; [reg | reg |]; apply IH1; [reg | reg | apply HXa].
Qed.

Theorem teq_abs l B rho delta A' rho' delta' R :
  teq l B rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  forall X E, cereg E -> cabs X B E rho delta -> teq l X E delta A' rho' delta' R.
Proof.
  intros D Gr Gr' X E GE HX; exact (cabs_amov l B X E rho delta GE Gr HX _ _ _ _ Gr' D).
Qed.
