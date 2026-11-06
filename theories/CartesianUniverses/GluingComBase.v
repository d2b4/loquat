(** Composition at the circle in the relation of C4's gluing family (Gluing.v)
    at it, stage by stage: [gs1_com], from a tube related where its cofibration
    holds and a base related at every stage; a stuck composition reads itself
    ([gs1_hcom]). The relation moves along the order on computations
    ([gs1_c0le]), since evaluation reads a composition's parts at one fuel less.
    With the instances of a tube at a later stage, which GluingComBool.v reads
    too. Part (n4e1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingS1Rules.v (CartesianCircle), whose
    [gs1_com] is this at one stage, with the circle's readings after Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2,
    Figs. 10 and 11 (p. 21). Departure: a tube is related at the stages [ctube]
    reads it, as the completeness model's premises have it (NbeKanIcomPrem.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingS1Per, CartesianUniverses.KanTyping,
    CartesianUniverses.GluingConvParts, CartesianUniverses.NbeKanS1Read,
    CartesianUniverses.NbeSbS1, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.Entailment,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require InstanceLaws Entailment Semantics.
From Loquat.CartesianUniverses Require Export GluingS1Per.
From Loquat.CartesianUniverses Require Import GluingConvParts KanTyping
  NbeKanS1Read NbeSbS1.
Import ListNotations.

(** * The relation along the order *)

(** A computation above one related to [u] at the circle is related to [u]. *)
Lemma gs1_c0le Delta u c : gs1 Delta u c -> forall d, cmono d -> c0le c d -> gs1 Delta u d.
Proof.
  induction 1 as [Delta u c t Hc Ht Hu | Delta u c r r' a a0 t' b Hc Ha E1 E2 Hu _ IHt _ IHw];
    intros d M L.
  - exact (gs1_nf _ _ _ _ (crnf_cle _ _ _ (cmono_c0mono _ M) L Hc) Ht Hu).
  - assert (LT : cle1 (chtube c) (chtube d)).
    { intros m sigma; destruct (L m) as (m' & V); exists m'; apply (vle_tube_base _ _ V). }
    assert (LB : cle1 (chbase c) (chbase d)).
    { intros m sigma; destruct (L m) as (m' & V); exists m'; apply (vle_tube_base _ _ V). }
    pose proof (cmono_tube_base _ M) as (MT & MB).
    apply (gs1_hcom _ _ _ _ _ _ _ _ _ (chcom_cle _ _ _ _ _ (cmono_c0mono _ M) L Hc) Ha E1 E2 Hu).
    + intros sigma Hs; exact (IHt sigma Hs _ (cmono_shift _ _ MT) (cle1_c0le _ _ (cle1_shift _ _ _ LT))).
    + intros sigma; exact (IHw sigma _ (cmono_shift _ _ MB) (cle1_c0le _ _ (cle1_shift _ _ _ LB))).
Qed.

(** * A tube at a later stage *)

(** At a stage [θ] of the composition's line where its cofibration holds, the
    tube's instance is the one [ctube] reads at [θ 0] and [θ]'s tail. *)
Lemma tube_sat theta sigma delta a :
  decide [] (csubst theta (cshift (csubst (dcomp sigma delta) a))) = true ->
  Semantics.sat (dcomp (dcomp (fun n => theta (S n)) sigma) delta) a.
Proof.
  intros Hs; apply (proj1 (decide_cshift_sat _ _)) in Hs; apply Semantics.sat_csubst in Hs.
  refine (proj1 (Semantics.sat_ext _ _ _ _) Hs); intros i; unfold dcomp; rewrite dsubst_comp; reflexivity.
Qed.

Lemma tube_ctx theta sigma Delta :
  dctx theta (dshift_ctx (dctx sigma Delta)) = dctx (dcomp (fun n => theta (S n)) sigma) Delta.
Proof.
  rewrite <- dctx_dshift, !dctx_comp; apply map_ext; intros X; apply ty_dsubst_ext; intros i.
  unfold dcomp; apply dsubst_ext; intros j; reflexivity.
Qed.

Lemma tube_tm theta sigma t :
  tm_dsubst theta (tm_dsubst (dup sigma) t) = tm_dsubst (dscons (theta 0) (dcomp (fun n => theta (S n)) sigma)) t.
Proof.
  rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| i]; [reflexivity |]; cbn.
  unfold dcomp, dshift_dim; rewrite dsubst_comp; reflexivity.
Qed.

(** * The composition at the circle *)

Section StageS1.

Variables (Delta : list ty) (r r' : dim) (a : cof) (T B : tm) (rho : cenv) (delta : stage) (t b : tm).
Hypotheses (G : cereg rho)
  (HK : kan_ok [] Delta TS1 (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     gs1 (dctx sigma Delta) (tm_dsubst (dscons x sigma) t) (ctube T rho delta sigma x))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))).

Local Notation c := (ceval (com TS1 r r' a T B) rho delta).

Theorem gs1_com sigma :
  gs1 (dctx sigma Delta) (tm_dsubst sigma (com TS1 (dsubst delta r) (dsubst delta r') (csubst delta a) t b))
    (comp_shift sigma c).
Proof.
  pose proof (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ HK) as HK'; cbn [map ty_dsubst] in HK'.
  rewrite !dsubst_comp, csubst_comp in HK'.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hcom.
  change (ty_dsubst1 _ TS1) with TS1 in Hcom.
  pose proof (creg_eval (com TS1 r r' a T B) _ delta G) as Rc.
  pose proof (cmono_shift sigma _ (proj1 Rc)) as Mc.
  cbn [tm_dsubst ty_dsubst]; rewrite !dsubst_comp, csubst_comp.
  change (fun n : nat => dsubst sigma (delta n)) with (dcomp sigma delta) in *.
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Eq.
  { (* The boundary: the base. *)
    apply dim_eqb_spec in Eq; rename Eq into Er.
    rewrite <- Er in Hcom |- *.
    refine (gs1_tm_eq _ _ _ _ (gs1_c0le _ _ _ (Hb sigma) _ Mc (proj2 (s1_cof_refl r r' a T B rho delta G sigma Er))) _).
    exact (E_sym _ _ _ _ _ (E_com_refl _ _ TS1 _ _ _ _ _ Hcom (Entailment.E_refl _ _))). }
  assert (Er : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r').
  { intros E; rewrite (proj2 (dim_eqb_spec _ _) E) in Eq; discriminate. }
  destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Ea.
  { (* The cofibration holds: the tube at the target. *)
    assert (Sa := proj1 (InstanceLaws.decide_csubst _ _) Ea).
    pose proof (Ht sigma (dsubst (dcomp sigma delta) r') Sa) as Gt.
    refine (gs1_tm_eq _ _ _ _ (gs1_c0le _ _ _ Gt _ Mc (proj2 (s1_cof_tube r r' a T B rho delta G sigma Er Sa))) _).
    pose proof (E_com_tube _ _ TS1 _ _ _ _ _ Hcom (decide_sound _ _ Ea)) as E.
    rewrite tm_dsubst1_dup in E; exact (E_sym _ _ _ _ _ E). }
  (* Otherwise the stuck composition, through the [com] itself. *)
  assert (Sa : ~ Semantics.sat (dcomp sigma delta) a).
  { intros H; rewrite (proj2 (InstanceLaws.decide_csubst _ _) H) in Ea; discriminate. }
  assert (Hy : forall y, entails [y] y) by (intros y; apply Entailment.E_hyp; now left).
  pose proof (cmono_tube_base _ Mc) as (MT & MB).
  apply (gs1_hcom _ _ _ _ _ _ _ (tm_dsubst (dup sigma) t) (tm_dsubst sigma b)
    (s1_chcom r r' a T B rho delta sigma Er Sa) Ea (Hy _) (Hy _)
    (Typing.E_refl _ _ _ _ Hcom)).
  - intros theta Hs.
    assert (Sq : seq theta (dscons (theta 0) (fun n => theta (S n)))) by (intros [| n]; reflexivity).
    set (s := fun n => theta (S n)) in Sq.
    assert (Hsat := tube_sat _ _ _ _ Hs).
    pose proof (Ht (dcomp s sigma) (theta 0) Hsat) as Gt.
    pose proof (proj2 (s1_c1_htube r r' a T B rho delta G sigma Er Sa s (theta 0))) as L.
    pose proof (gs1_c0le _ _ _ Gt _ (cmono_shift _ _ MT) (cle1_c0le _ _ L)) as G1.
    refine (gs1_ext _ _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_seq _ _ _ (proj1 (creg_tube_base _ (creg_shift sigma _ Rc))) Sq))).
    rewrite tube_ctx, tube_tm.
    exact G1.
  - intros s.
    pose proof (Hb (dcomp s sigma)) as Gb.
    pose proof (proj2 (s1_c1_hbase r r' a T B rho delta G sigma Er Sa s)) as L.
    pose proof (gs1_c0le _ _ _ Gb _ (cmono_shift _ _ MB) (cle1_c0le _ _ L)) as G1.
    rewrite dctx_comp, tm_dsubst_comp; exact G1.
Qed.

End StageS1.

(** * Examples *)

(** [base] stays related along the order, from itself. *)
Example gs1_c0le_base : gs1 [] tbase (fun _ _ => RNf tbase).
Proof.
  apply (gs1_c0le _ _ _ gs1_base); [intros m m' _ s; apply rle_refl |].
  intros m; exists m; apply rle_refl.
Qed.
