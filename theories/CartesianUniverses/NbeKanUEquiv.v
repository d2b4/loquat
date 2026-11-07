(** The equivalences of [com_u]'s codes related from the bundle, in
    C4's completeness model (C4's Norm, part (n3d8h2c2d3b),
    docs/plans/c4-norm.md): NbeKanUHyps.v's bundle gives
    NbeKanUCong.v's [cuhyps_equiv] ([cuhyps_equiv_bundle]), the two
    split equivalences related at the type of equivalences from the
    part to the base, and those types equal, at every later stage where
    the cofibration [α ∨ r = r'] holds. Where [α] holds, by
    NbeKanCoeEquivPair.v's [cuhyps_equiv_tube]; along a trivial
    direction ([cuhyps_equiv_refl]), each split is related to its
    side's identity equivalence of the base by NbeSplit.v's
    [cper_split], since at the later stages where [α] holds its first
    branch is (NbeKanCoeEquivRefl.v's [cper_coe_equiv_id]), and the two
    identity equivalences are related (NbeSemIdEquiv.v's
    [cper_id_equiv]). So NbeKanUReduce.v's [cuhyps_kan_off] needs only
    the clauses where the cofibrations fail ([cuhyps_kan_of_off]).

    Source: Written here, following NbeKanUFun.v's
    [cper_com_u_fun_refl]. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanCoeEquivRefl.
From Loquat.CartesianUniverses Require Import NbeKanUReduce NbeSemIdEquiv NbeSplit.
Import ListNotations.

Section Equiv.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis H : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta.

Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).
Local Notation P' := (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b').
Local Notation F := (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b))).
Local Notation F' :=
  (tsplit a' (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) (ceq r1 r1') (id_equiv (TEl b'))).

(** Along a trivial direction, the identity equivalences of the two bases
    are related at the type of equivalences from the part to the base. *)
Lemma cper_id_equiv_part : dsubst delta r = dsubst delta r' ->
  cper (equiv (TEl P) (TEl b)) rho delta (ceval (id_equiv (TEl b)) rho delta) (ceval (id_equiv (TEl b')) rho' delta).
Proof.
  intros Ed.
  pose proof (cper_univ_bases _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as UB.
  pose proof (cper_sym _ _ _ _ _ G (cper_univ_part_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ed)) as BP.
  pose proof (cteq_equiv_el j b P b b rho rho delta G G BP (cper_refl _ _ _ _ _ G BP)) as Tb.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G Tb) (cper_id_equiv j b b' rho rho' delta G G' UB)).
Qed.

(** An evaluation at a later stage, moved from that stage's closure. *)
Lemma cper_equiv_part_moved s u u' E E' : cereg E -> cereg E' ->
  cper (equiv (TEl P) (TEl b)) (cenv_shift s rho) (dcomp s delta)
    (ceval u (cenv_shift s E) (dcomp s delta)) (ceval u' (cenv_shift s E') (dcomp s delta)) ->
  cper (equiv (TEl P) (TEl b)) (cenv_shift s rho) (dcomp s delta)
    (comp_shift s (ceval u E delta)) (comp_shift s (ceval u' E' delta)).
Proof.
  intros GE GE' X.
  refine (cper_l_eq _ _ _ _ _ _ (cereg_shift s _ G) (creg_shift _ _ (creg_eval _ _ _ GE))
            (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ GE)) _).
  exact (cper_r_eq _ _ _ _ _ _ (cereg_shift s _ G) (creg_shift _ _ (creg_eval _ _ _ GE'))
           (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ GE')) X).
Qed.

(** Along a trivial direction, the left split equivalence is related to its
    base's identity equivalence. *)
Lemma cper_split_id_equiv : dsubst delta r = dsubst delta r' ->
  cper (equiv (TEl P) (TEl b)) rho delta (ceval F rho delta) (ceval (id_equiv (TEl b)) rho delta).
Proof.
  intros Ed.
  pose proof (cper_id_equiv_part Ed) as I.
  apply (cper_split _ _ _ _ _ _ _ _ _ G G (cper_refl _ _ _ _ _ G I)).
  - intros s Ha; apply (cper_equiv_part_moved _ _ _ _ _ G G).
    refine (cper_coe_equiv_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ G) (cereg_shift s _ G') (cuhyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) (entails_nil_sat _ _ Ha) _).
    rewrite !dsubst_dcomp, Ed; reflexivity.
  - intros s _; exact (cper_shift _ _ _ _ _ s G (cper_refl _ _ _ _ _ G I)).
Qed.

(** Along a trivial direction, the two split equivalences are related
    at the type of equivalences from the part to the base, and the two
    types are equal. *)
Theorem cuhyps_equiv_refl : dsubst delta r = dsubst delta r' ->
  cteq j (equiv (TEl P) (TEl b)) rho delta (equiv (TEl P') (TEl b')) rho' delta /\
  cper (equiv (TEl P) (TEl b)) rho delta (ceval F rho delta) (ceval F' rho' delta).
Proof.
  intros Ed.
  pose proof (cper_univ_bases _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as UB.
  pose proof (cuhyps_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H (or_intror Ed)) as UP.
  split; [exact (cteq_equiv_el _ _ _ _ _ _ _ _ G G' UP UB) |].
  pose proof (cper_id_equiv_part Ed) as I.
  assert (Gs : forall s, cereg (cenv_shift s rho)) by (intros s; apply cereg_shift, G).
  assert (Gs' : forall s, cereg (cenv_shift s rho')) by (intros s; apply cereg_shift, G').
  assert (Eds : forall s, dsubst (dcomp s delta) r = dsubst (dcomp s delta) r')
    by (intros s; rewrite !dsubst_dcomp, Ed; reflexivity).
  pose proof (fun s => cuhyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) as Hs.
  pose proof (cper_split_id_equiv Ed) as L.
  assert (R : cper (equiv (TEl P) (TEl b)) rho delta (ceval F' rho' delta) (ceval (id_equiv (TEl b')) rho' delta)).
  { apply (cper_split _ _ _ _ _ _ _ _ _ G G' (cper_refl_r _ _ _ _ _ G I)).
    - intros s Ha'.
      destruct H as (_ & _ & Ea & _).
      pose proof (proj2 (Ea s) (entails_nil_sat _ _ Ha')) as Ha.
      pose proof (cper_coe_equiv_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs s) (Gs' s) (Hs s) Ha) as X1.
      pose proof (cper_coe_equiv_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs s) (Gs' s) (Hs s) Ha (Eds s)) as X2.
      pose proof (cper_equiv_part_moved _ _ _ _ _ G G' X1) as Y1; pose proof (cper_equiv_part_moved _ _ _ _ _ G G X2) as Y2.
      pose proof (cper_shift _ _ _ _ _ s G I) as Y3.
      exact (cper_trans _ _ _ _ _ _ (Gs s) (cper_sym _ _ _ _ _ (Gs s) Y1) (cper_trans _ _ _ _ _ _ (Gs s) Y2 Y3)).
    - intros s _; exact (cper_shift _ _ _ _ _ s G (cper_refl_r _ _ _ _ _ G I)). }
  exact (cper_trans _ _ _ _ _ _ G L (cper_trans _ _ _ _ _ _ G I (cper_sym _ _ _ _ _ G R))).
Qed.

(** Where the cofibration holds, the same. *)
Corollary cuhyps_equiv_on : Semantics.sat delta (cor a (ceq r r')) ->
  cteq j (equiv (TEl P) (TEl b)) rho delta (equiv (TEl P') (TEl b')) rho' delta /\
  cper (equiv (TEl P) (TEl b)) rho delta (ceval F rho delta) (ceval F' rho' delta).
Proof.
  intros [Ha | Ed]; [exact (cuhyps_equiv_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha) | exact (cuhyps_equiv_refl Ed)].
Qed.

End Equiv.

(** * The equivalences from the bundle *)

(** The bundle gives the equivalences of the two [com_u] codes related
    where the cofibration holds, at every later stage. *)
Theorem cuhyps_equiv_bundle j r r1 r' r1' a a' t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta -> cuhyps_equiv j r r1 r' r1' a a' t t' b b' rho rho' delta.
Proof.
  intros G G' H sigma Ds.
  exact (cuhyps_equiv_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
           (cuhyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' H) (proj1 (decide_csubst _ _) Ds)).
Qed.

(** So the Kan clauses of [com_u]'s codes hold given them at the
    identity stage where the cofibrations fail, at every closure. *)
Corollary cuhyps_kan_of_off j : (forall rho rho' delta, cereg rho -> cereg rho' -> cuhyps_off j rho rho' delta) ->
  forall rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Proof. intros Off; apply (cuhyps_kan_off j Off); intros; apply cuhyps_equiv_bundle; assumption. Qed.
