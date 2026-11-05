(** Derivations moved to another left closure in C4's completeness
    model, one type former at a time (C4's Norm, part (n3d8h2c1a1),
    docs/plans/c4-norm.md): [amov X E dX B ρ δ] says that every
    derivation of [teq l] with [B] under [ρ] at [δ] on the left moves,
    with the same right side and relation, to [X] under [E] at [dX].
    Each type former of [B] moves when its parts do, at the
    environments and stages at which the clauses of [teq_] read them;
    NbeAbsMove.v's [teq_abs] is these lemmas put together along the
    type. Stated for every derivation at the parts, not only those of
    one derivation, so that a move whose parts are moved along a
    renaming or a shift of dimensions, as at the types of
    equivalences, can be taken by similarity (NbeSimLevels.v).

    Source: Written here, following the cases of C4's [teq_abs]
    (NbeAbsMove.v), each by induction on the derivation at its former,
    whose right side may be folded back into a Glue type on its
    cofibration or a decoding ([teq_glue_r], [teq_el_r]): at
    decodings by [teq_el_cof] (NbeElCof.v); at Σ, path and Glue types,
    whose relations read the left side's reflections, endpoints and
    [unglue]s, by the clause rebuilt at the moved closure, whose
    relation is the original's by [teq_irrel_l] (NbePerTrans.v). C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeElCof, CartesianUniverses.NbePerTrans,
    CartesianUniverses.NbePerLeft, CartesianUniverses.NbePerLift,
    CartesianUniverses.NbePerLaws, CartesianUniverses.Equivalences,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeElCof.
From Loquat.CartesianUniverses Require Import NbePerTrans NbePerLeft NbePerLift NbePerLaws Equivalences.
Import ListNotations.

(** * The move *)

(** [amov l X E dX B ρ δ]: a derivation at [B] under [ρ] at [δ] moves
    to [X] under [E] at [dX], with the same right side and relation. *)
Definition amov (l : nat) (X : ty) (E : cenv) (dX : stage) (B : ty) (rho : cenv) (delta : stage) : Prop :=
  forall Y rY dY R, cereg rY -> teq l B rho delta Y rY dY R -> teq l X E dX Y rY dY R.

(** The relation of a rebuilt clause is the original's: the right side
    is the same. *)
Lemma teq_relabel l B rho X E delta Y rY dY R RX : cereg rho -> cereg E -> cereg rY ->
  teq l B rho delta Y rY dY R -> teq l X E delta Y rY dY RX -> teq l X E delta Y rY dY R.
Proof.
  unfold teq; intros G0 GE GY D0 DX.
  apply (teq_releq _ _ _ _ _ _ _ _ _ DX).
  exact (teq_irrel_l l (uels l) (fun j _ => uels_creg l j) (fun j Hj => proj1 (uels_laws _ _ Hj))
           _ _ _ _ _ _ _ _ _ _ _ (cereg_mono _ G0) (cereg_mono _ GE) (cereg_mono _ GY) D0 DX).
Qed.

(** The relation of a derivation is closed under cofinal computations. *)
Lemma teq_ccofx l A rho delta A' rho' delta' R : teq l A rho delta A' rho' delta' R ->
  cereg rho -> cereg rho' -> ccofx R.
Proof. intros D G G'; exact (proj2 (teq_cof_lvl l _ _ _ _ _ _ _ D G G')). Qed.

(** * The formers *)

(** The formers that read no environment. *)
Definition ty_const (A : ty) : Prop :=
  match A with TBool | TS1 | TU _ => True | _ => False end.

Lemma amov_const l A E rho delta : ty_const A -> amov l A E delta A rho delta.
Proof.
  intros HA Y rY dY R GY D; revert HA GY; unfold teq in *.
  induction D; intros HA GY; cbn [ty_const] in HA; try contradiction.
  - apply teq_bool; assumption.
  - apply teq_s1; assumption.
  - apply teq_univ; assumption.
  - apply teq_glue_r; [destruct A; cbn [ty_const] in HA; try contradiction; exact I | exact H0 |].
    apply IHD; [exact HA | exact GY].
  - apply (teq_el_r _ _ _ _ _ _ _ _ Rn);
      [destruct A; cbn [ty_const] in HA; try contradiction; exact I | exact H0 | | exact H3 | exact H5 | exact H7].
    intros A1 d1 Hc; apply H2; [exact Hc | exact HA | reg].
Qed.

(** A decoding moves to one whose code computes cofinally with its
    own. *)
Lemma amov_el l x t E rho delta : cereg E -> cereg rho ->
  ccof (ceval x E delta) (ceval t rho delta) -> amov l (TEl x) E delta (TEl t) rho delta.
Proof.
  intros GE Gr C Y rY dY R GY D.
  exact (teq_el_cof l (uels l) (fun j _ => uels_creg l j) (fun j Hj => proj2 (uels_laws _ _ Hj))
           (fun j Hj => uels_cof _ _ Hj) t rho delta _ _ _ R D Gr GY x E delta GE C).
Qed.

(** Π, its domain at every renaming and shift, its family at every
    regular argument. *)
Lemma amov_pi l X1 X2 B1 B2 E rho delta : cereg E -> cereg rho ->
  (forall xi sigma, amov l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta)
                      B1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
  (forall xi sigma a, creg a ->
     amov l X2 (ccons a (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma delta)
       B2 (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)) ->
  amov l (TPi X1 X2) E delta (TPi B1 B2) rho delta.
Proof.
  intros GE Gr HX1 HX2.
  enough (K : forall A r d Y rY dY R, teq l A r d Y rY dY R -> A = TPi B1 B2 -> r = rho -> d = delta ->
            cereg rY -> teq l (TPi X1 X2) E delta Y rY dY R)
    by (intros Y rY dY R GY D; exact (K _ _ _ _ _ _ _ D eq_refl eq_refl eq_refl GY)).
  unfold teq; intros A r d Y rY dY R D; induction D; intros HA Hr Hd GY; try discriminate HA.
  - injection HA as -> ->; subst.
    apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [| | exact H3].
    + intros xi sigma; apply HX1; [reg | apply H].
    + intros xi sigma a a' Ha.
      destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ (H xi sigma) Ha) as [Ca Ca'].
      apply HX2; [exact Ca | reg | apply H1, Ha].
  - apply teq_glue_r; [exact I | exact H0 |]; apply IHD; assumption.
  - apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact I | exact H0 | | exact H3 | exact H5 | exact H7].
    intros A1 d1 Hc; apply H2; [exact Hc | exact HA | exact Hr | exact Hd | reg].
Qed.

(** Σ, whose relation reads the reflections at the left family. *)
Lemma amov_sigma l X1 X2 B1 B2 E rho delta : cereg E -> cereg rho ->
  amov l X1 E delta B1 rho delta ->
  (forall a, creg a -> amov l X2 (ccons a E) delta B2 (ccons a rho) delta) ->
  (forall xi sigma, amov l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma delta)
                      B1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
  (forall xi sigma a, creg a ->
     amov l X2 (ccons a (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma delta)
       B2 (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)) ->
  amov l (TSigma X1 X2) E delta (TSigma B1 B2) rho delta.
Proof.
  intros GE Gr HXa HXb HXc HXd.
  enough (K : forall A r d Y rY dY R, teq l A r d Y rY dY R -> A = TSigma B1 B2 -> r = rho -> d = delta ->
            cereg rY -> teq l (TSigma X1 X2) E delta Y rY dY R)
    by (intros Y rY dY R GY D; exact (K _ _ _ _ _ _ _ D eq_refl eq_refl eq_refl GY)).
  intros A r d Y rY dY R D; unfold teq in D; induction D; intros HA Hr Hd GY; try discriminate HA.
  - injection HA as -> ->; subst.
    refine (teq_relabel l (TSigma B1 B2) rho _ E delta _ _ _ R _ Gr GE GY _ _).
    + apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB); assumption.
    + apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB); [| | | | | apply releq_refl].
      * apply HXa; [exact GY | exact D].
      * intros a a' Ha; destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ D Ha) as [Ca Ca'].
        apply HXb; [exact Ca | reg | apply H, Ha].
      * intros xi sigma; apply HXc; [reg | apply H1].
      * intros xi sigma a a' Ha; destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ (H1 xi sigma) Ha) as [Ca Ca'].
        apply HXd; [exact Ca | reg | apply H3, Ha].
      * intros xi sigma a a' Ha e' He.
        destruct (teq_creg_lvl l _ _ _ _ _ _ _ _ _ (H1 xi sigma) Ha) as [Ca Ca'].
        apply (creflect_rel_lvl l); [reg | reg | exact He |].
        apply HXd; [exact Ca | reg | apply H3, Ha].
  - apply teq_glue_r; [exact I | exact H0 |]; apply IHD; assumption.
  - apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact I | exact H0 | | exact H3 | exact H5 | exact H7].
    intros A1 d1 Hc; apply H2; [exact Hc | exact HA | exact Hr | exact Hd | reg].
Qed.

(** Path types, whose relation reads the left endpoints: the line at
    every shift and dimension, its ends, and endpoints computing
    cofinally. *)
Lemma amov_path l X1 x0 x1 B1 b0 b1 E rho delta : cereg E -> cereg rho ->
  (forall sigma r, amov l X1 (cenv_shift sigma E) (dscons r (dcomp sigma delta))
                     B1 (cenv_shift sigma rho) (dscons r (dcomp sigma delta))) ->
  amov l X1 E (dscons d0 delta) B1 rho (dscons d0 delta) ->
  amov l X1 E (dscons d1 delta) B1 rho (dscons d1 delta) ->
  ccof (ceval x0 E delta) (ceval b0 rho delta) -> ccof (ceval x1 E delta) (ceval b1 rho delta) ->
  amov l (TPath X1 x0 x1) E delta (TPath B1 b0 b1) rho delta.
Proof.
  intros GE Gr HXa HXb HXc C0 C1.
  enough (K : forall A r d Y rY dY R, teq l A r d Y rY dY R -> A = TPath B1 b0 b1 -> r = rho ->
            d = delta -> cereg rY -> teq l (TPath X1 x0 x1) E delta Y rY dY R)
    by (intros Y rY dY R GY D; exact (K _ _ _ _ _ _ _ D eq_refl eq_refl eq_refl GY)).
  intros A r d Y rY dY R D; unfold teq in D; induction D; intros HA Hr Hd GY; try discriminate HA.
  - injection HA as -> -> ->; subst.
    refine (teq_relabel l (TPath B1 b0 b1) rho _ E delta _ _ _ R _ Gr GE GY _ _).
    + apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1); assumption.
    + apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1); [| | | | | apply releq_refl].
      * intros sigma r; apply HXa; [reg | apply H].
      * apply HXb; [exact GY | exact D1].
      * apply HXc; [exact GY | exact D2].
      * exact (teq_ccofx l _ _ _ _ _ _ _ D1 Gr GY _ _ _ _ H1
                 (ccof_sym _ _ C0) (ccof_refl _) (creg_eval _ _ _ GE) (creg_eval _ _ _ GY)).
      * exact (teq_ccofx l _ _ _ _ _ _ _ D2 Gr GY _ _ _ _ H2
                 (ccof_sym _ _ C1) (ccof_refl _) (creg_eval _ _ _ GE) (creg_eval _ _ _ GY)).
  - apply teq_glue_r; [exact I | exact H0 |]; apply IHD; assumption.
  - apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact I | exact H0 | | exact H3 | exact H5 | exact H7].
    intros A1 d1 Hc; apply H2; [exact Hc | exact HA | exact Hr | exact Hd | reg].
Qed.

(** Glue types: their parts at the shifts at which the clauses read
    them, and equivalences computing cofinally there. Off its
    cofibration the relation reads the left [unglue]s; on it, the
    type is its part [T]. *)
Lemma amov_glue l a X1 g X2 T f B E rho delta : cereg E -> cereg rho ->
  amov l X1 E delta T rho delta -> amov l X2 E delta B rho delta ->
  (forall sigma, amov l X1 (cenv_shift sigma E) (dcomp sigma delta) T (cenv_shift sigma rho) (dcomp sigma delta)) ->
  (forall sigma s, amov l X1 (cenv_shift s (cenv_shift sigma E)) (dcomp s (dcomp sigma delta))
                     T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) ->
  (forall sigma, amov l X2 (cenv_shift sigma E) (dcomp sigma delta) B (cenv_shift sigma rho) (dcomp sigma delta)) ->
  ccof (ceval g E delta) (ceval f rho delta) ->
  (forall sigma, ccof (ceval g (cenv_shift sigma E) (dcomp sigma delta))
                   (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) ->
  (forall sigma, amov l (equiv X1 X2) (cenv_shift sigma E) (dcomp sigma delta)
                   (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta)) ->
  amov l (TGlue a X1 g X2) E delta (TGlue a T f B) rho delta.
Proof.
  intros GE Gr HX1 HX2 HX3 HX4 HX5 Cg Cgs HXE.
  enough (K : forall A r d Y rY dY R, teq l A r d Y rY dY R -> A = TGlue a T f B -> r = rho ->
            d = delta -> cereg rY -> teq l (TGlue a X1 g X2) E delta Y rY dY R)
    by (intros Y rY dY R GY D; exact (K _ _ _ _ _ _ _ D eq_refl eq_refl eq_refl GY)).
  intros A r d Y rY dY R D; unfold teq in D; induction D; intros HA Hr Hd GY; try discriminate HA.
  - (* off the cofibration, whose relation reads the left [unglue]s *)
    injection HA as -> -> -> ->; subst.
    pose proof (teq_ccofx l _ _ _ _ _ _ _ D Gr GY) as K0.
    assert (KB : forall sigma, ccofx (RB sigma)).
    { intros sigma; exact (teq_ccofx l _ _ _ _ _ _ _ (H2 sigma) (cereg_shift _ _ Gr) (cereg_shift _ _ GY)). }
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
    refine (teq_relabel l (TGlue a T f B) rho _ E delta _ _ _ R _ Gr GE GY _ _).
    + apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2 _ RE); assumption.
    + apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2 _ RE);
        [exact H | exact H0 | exact H1 | | | | | | | | | | apply releq_refl | |].
      * apply HX2; [exact GY | exact D].
      * intros sigma; apply HX5; [reg | apply H2].
      * intros sigma Hd; apply HX3; [reg | apply H4, Hd].
      * intros sigma s0 Hd; apply HX4; [reg | apply H6, Hd].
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
      * intros sigma Hd; apply HXE; [reg | apply H14, Hd].
      * intros sigma Hd.
        refine (teq_ccofx l _ _ _ _ _ _ _ (H14 sigma Hd) (cereg_shift _ _ Gr) (cereg_shift _ _ GY) _ _ _ _
                  (H16 sigma Hd) _ (ccof_refl _) _ _); [apply ccof_sym, Cgs | apply creg_eval; reg
                                                         | apply creg_eval; reg].
  - (* on the cofibration *)
    injection HA as -> -> -> ->; subst.
    apply teq_glue_l; [exact H | apply HX1; [exact GY | exact D]].
  - apply teq_glue_r; [subst; exact H | exact H0 |]; apply IHD; assumption.
  - apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [subst; exact H | exact H0 | | exact H3 | exact H5 | exact H7].
    intros A1 d1 Hc; apply H2; [exact Hc | exact HA | exact Hr | exact Hd | reg].
Qed.
