(** The Kan predicate of C3's completeness model (NbeKan.v) at a
    path type, from it at the line of the path type with its two
    dimensions exchanged, at the shifted environments: [com] at a path type is [com_path], whose
    applications to a dimension are compositions in the line, with the
    left side's tube applied on [α] and the endpoints on [x = 0] and
    [x = 1]; their tubes and bases are related by gluing splits
    (NbeSplit.v), and their endpoints are read by the boundary
    equation [E_com_tube] at [x = 0] and [x = 1].

    Source: Written here, following C2's NbeKanPath.v (CartesianGlue),
    unchanged but for a branch at the circle, a right side that its head
    excludes, in the induction on the right side; C2's file follows
    C1c's NbeKanPath.v (CartesianPiSigma). Departure: [ckan_path] finds
    the right side by induction on it, as NbeKanBool.v's [ckan_bool]
    does, a Glue type whose cofibration holds along the line reducing to
    its [T] (NbeKan.v's [ckan_at_glue_r]), where C1c's reads it off the
    head. C1c's file follows C1c's OpenKanPath.v, whose case of path
    types ([kan_comp_path]) it reads in the completeness model, after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (p. 23), case Pa-C of its proof (p. 26). The predicate
    (NbeKan.v) relates two compositions at the target, and a composition
    to its tube's end where its cofibration holds: the theorem's (2) and
    (3), and the first conclusion of its (1), read in the completeness
    model, from any [r] to any [r'] where the theorem's go from [i0] to
    [i1]. It also relates a composition along a trivial direction to its
    base, which the theorem does not state, and it does not state the
    second conclusion of (1), the composition forced equal to its
    reduct.

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianCircle Require Export NbeKanPathLaws.
From Loquat.CartesianCircle Require Import KanTyping NbePlam NbeSplit NbeSemPi NbeBeta
  EvalSimilar.
Import ListNotations.

(** * The case at path types *)

Section Path.

Variables (A A' : ty) (a0 a1 a0' a1' : tm) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Er : dsubst delta r = dsubst delta r1) (Er' : dsubst delta r' = dsubst delta r1')
  (Ea : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a')
  (HL : forall sigma x, cteq (TPath A a0 a1) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (TPath A' a0' a1') (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))
  (Hb : cper (TPath A a0 a1) rho (dscons (dsubst delta r) delta)
     (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper (TPath A a0 a1) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper (TPath A a0 a1) (cenv_shift sigma rho)
       (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

Local Notation X := (ty_dsubst dswap A).

(** The left side's tube applied at an endpoint is the endpoint, where
    [α] holds, on either side. *)
Lemma tube_at_end bb tau z : Semantics.sat (dcomp tau delta) a ->
  let E := dscons z (dscons (dend bb) (dcomp tau delta)) in
  let d := ceval (tend bb a0 a1) (cenv_shift tau rho) (dscons z (dcomp tau delta)) in
  cper X (cenv_shift tau rho) E
    (ceval (papp (tm_dsubst dins1 t) (dvar 1)) (cenv_shift tau rho) E) d /\
  cper X (cenv_shift tau rho) E
    (ceval (papp (tm_dsubst dins1 t') (dvar 1)) (cenv_shift tau rho') E) d.
Proof.
  intros Ha E d.
  assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  assert (G1' : cereg (cenv_shift tau rho')) by cregs.
  pose proof (Ht tau z Ha) as P.
  pose proof (cteq_refl _ _ _ _ _ _ (HL tau z)) as TL.
  pose proof (cper_end bb _ _ _ _ _ _ _ P) as P1.
  pose proof (cper_end bb _ _ _ _ _ _ _ (cper_sym _ _ _ _ _ _ _ _ TL P)) as P2.
  split; apply (cper_swap _ _ _ _ _ _ _ G1); apply cper_l_papp_ins1;
    [exact G1 | exact G1 | exact P1 | exact G1 | exact G1' | exact P2].
Qed.

(** The same, at every later stage. *)
Lemma tube_at_end_shift bb tau z sigma :
  let E := dscons z (dscons (dend bb) (dcomp tau delta)) in
  let d := ceval (tend bb a0 a1) (cenv_shift tau rho) (dscons z (dcomp tau delta)) in
  Semantics.sat (dcomp (dcomp sigma tau) delta) a ->
  cper X (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma E)
    (comp_shift sigma (ceval (papp (tm_dsubst dins1 t) (dvar 1)) (cenv_shift tau rho) E))
    (comp_shift sigma d) /\
  cper X (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma E)
    (comp_shift sigma (ceval (papp (tm_dsubst dins1 t') (dvar 1)) (cenv_shift tau rho') E))
    (comp_shift sigma d).
Proof.
  intros E d Ha.
  assert (Q : seq (dscons (dsubst sigma z) (dscons (dend bb) (dcomp (dcomp sigma tau) delta)))
                (dcomp sigma E)).
  { intros n; unfold E; rewrite (seq_dcomp_dscons2 sigma z (dend bb) _ n).
    destruct n as [| [| n]]; [reflexivity | destruct bb; reflexivity |].
    apply (dcomp_assoc _ _ _ n). }
  assert (Q1 := seq_line sigma tau delta z _ eq_refl).
  destruct (tube_at_end bb (dcomp sigma tau) (dsubst sigma z) Ha) as (P1 & P2).
  assert (G1 : cereg (cenv_shift (dcomp sigma tau) rho)) by cregs.
  assert (Ge : ceenv (cenv_shift (dcomp sigma tau) rho) (cenv_shift sigma (cenv_shift tau rho)))
    by (apply ceenv_sym, ceenv_shift_comp, G).
  assert (G2 : cereg (cenv_shift sigma (cenv_shift tau rho))) by cregs.
  split; [refine (cper_ext X _ _ _ _ _ _ _ _ G1 G2 Ge Q _ _ _ _ P1)
         | refine (cper_ext X _ _ _ _ _ _ _ _ G1 G2 Ge Q _ _ _ _ P2)];
    first [apply (comp_eq_shift_eval _ _ _ _ _ _ G Q) | apply (comp_eq_shift_eval _ _ _ _ _ _ G' Q)
          | apply (comp_eq_shift_eval _ _ _ _ _ _ G Q1) | apply creg_shift, creg_eval; cregs].
Qed.

(** The endpoints of the two lines, at a stage that reads [x] as the
    endpoint. *)
Lemma end_ref bb tau z :
  let E := dscons z (dscons (dend bb) (dcomp tau delta)) in
  cteq X (cenv_shift tau rho) E X (cenv_shift tau rho) E /\
  cper X (cenv_shift tau rho) E (ceval (tend bb a0 a1) (cenv_shift tau rho) (dscons z (dcomp tau delta)))
    (ceval (tend bb a0' a1') (cenv_shift tau rho') (dscons z (dcomp tau delta))).
Proof.
  intros E.
  assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  destruct (cteq_end bb _ _ _ _ _ _ _ _ _ _ (HL tau z)) as (T & P).
  split; [apply (cteq_swap _ _ _ _ _ _ _ G1 G1); exact (cteq_refl _ _ _ _ _ _ T) |].
  apply (cper_swap _ _ _ _ _ _ _ G1); exact P.
Qed.

(** At a stage that reads [x] as an endpoint, the tubes of both
    sides are related to the endpoint. *)
Lemma tube_end_both bb tau z :
  let E := dscons z (dscons (dend bb) (dcomp tau delta)) in
  let d := ceval (tend bb a0 a1) (cenv_shift tau rho) (dscons z (dcomp tau delta)) in
  cper X (cenv_shift tau rho) E (ceval (com_path_tube a0 a1 a t) (cenv_shift tau rho) E) d /\
  cper X (cenv_shift tau rho) E (ceval (com_path_tube a0' a1' a' t') (cenv_shift tau rho') E) d.
Proof.
  intros E d.
  assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  assert (G1' : cereg (cenv_shift tau rho')) by cregs.
  destruct (end_ref bb tau z) as (T & R); fold E in T, R.
  pose proof (cper_refl _ _ _ _ _ _ _ _ T R) as D.
  split.
  - apply (cper_tube_end bb); [exact G1 | exact G1 | reflexivity | exact T | exact D
                              | apply cper_l_ins1; [exact G1 | exact G1 | exact D] |].
    intros sigma He.
    apply decide_complete, InstanceLaws.decide_csubst, InstanceLaws.sat_tube_stage in He.
    exact (proj1 (tube_at_end_shift bb tau z sigma He)).
  - apply (cper_tube_end bb); [exact G1 | exact G1' | reflexivity | exact T | exact D
                              | apply cper_l_ins1; [exact G1 | exact G1'
                                                    | exact (cper_sym _ _ _ _ _ _ _ _ T R)] |].
    intros sigma He.
    apply decide_complete, InstanceLaws.decide_csubst, InstanceLaws.sat_tube_stage, Ea in He.
    exact (proj2 (tube_at_end_shift bb tau z sigma He)).
Qed.

(** The tubes of the compositions under [Λx], at a stage where [α], or
    [x = 0], or [x = 1] holds. *)
Lemma tube_rel tau z w : Semantics.sat (dcomp tau delta) a \/ w = d0 \/ w = d1 ->
  let E := dscons z (dscons w (dcomp tau delta)) in
  cper X (cenv_shift tau rho) E (ceval (com_path_tube a0 a1 a t) (cenv_shift tau rho) E)
    (ceval (com_path_tube a0' a1' a' t') (cenv_shift tau rho') E).
Proof.
  intros H E.
  assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  assert (G1' : cereg (cenv_shift tau rho')) by cregs.
  destruct H as [Ha | [Hw | Hw]].
  - pose proof (proj1 (Ea tau) Ha) as Ha'.
    assert (He : forall c, Semantics.sat (dcomp tau delta) c ->
               entails [] (csubst E (cshift (cshift c))))
      by (intros c Hc; apply InstanceLaws.sat_entails_nil; rewrite !sat_cshift; exact Hc).
    apply (cper_l_ccof _ _ _ (ceval (papp (tm_dsubst dins1 t) (dvar 1)) (cenv_shift tau rho) E));
      [exact G1 | apply creg_eval, G1 | apply ccof_sym, ccof_split_l; [exact G1 | apply He, Ha] |].
    apply (cper_r_ccof _ _ _ _ (ceval (papp (tm_dsubst dins1 t') (dvar 1)) (cenv_shift tau rho') E));
      [exact G1 | apply creg_eval, G1' | apply ccof_sym, ccof_split_l; [exact G1' | apply He, Ha'] |].
    apply (cper_swap _ _ _ _ _ _ _ G1).
    apply cper_l_papp_ins1; [exact G1 | exact G1 |].
    apply cper_r_papp_ins1; [exact G1 | exact G1' |].
    exact (cper_path_line _ _ _ _ _ _ _ w G1 (Ht tau z Ha)).
  - subst w; change d0 with (dend false) in E.
    destruct (tube_end_both false tau z) as (P & P'); destruct (end_ref false tau z) as (T & _).
    exact (cper_trans _ _ _ _ _ _ _ _ _ T P (cper_sym _ _ _ _ _ _ _ _ T P')).
  - subst w; change d1 with (dend true) in E.
    destruct (tube_end_both true tau z) as (P & P'); destruct (end_ref true tau z) as (T & _).
    exact (cper_trans _ _ _ _ _ _ _ _ _ T P (cper_sym _ _ _ _ _ _ _ _ T P')).
Qed.

(** At the source, the tube under [Λx] is the base under [Λx]. *)
Lemma adj_rel tau w : Semantics.sat (dcomp tau delta) a \/ w = d0 \/ w = d1 ->
  let q := dsubst (dcomp tau delta) r in
  let E := dscons q (dscons w (dcomp tau delta)) in
  cper X (cenv_shift tau rho) E (ceval (com_path_tube a0 a1 a t) (cenv_shift tau rho) E)
    (ceval (com_path_base b) (cenv_shift tau rho) (dscons w (dcomp tau delta))).
Proof.
  intros H q E.
  assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  assert (End : forall bb, w = dend bb ->
    cper X (cenv_shift tau rho) E (ceval (com_path_tube a0 a1 a t) (cenv_shift tau rho) E)
      (ceval (com_path_base b) (cenv_shift tau rho) (dscons w (dcomp tau delta)))).
  { intros bb ->.
    destruct (tube_end_both bb tau q) as (P & _); destruct (end_ref bb tau q) as (T & _).
    fold E in P, T.
    refine (cper_trans _ _ _ _ _ _ _ _ _ T P _).
    apply (cper_swap _ _ _ _ _ _ _ G1).
    apply cper_r_base; [exact G1 | exact G |].
    pose proof (cper_end bb _ _ _ _ _ _ _ (cper_shift _ _ _ _ _ tau G Hb)) as P1.
    assert (Q : seq (dcomp tau (dscons (dsubst delta r) delta)) (dscons q (dcomp tau delta)))
      by (intros [| n]; [symmetry; apply dsubst_dcomp | reflexivity]).
    destruct (cper_reg _ _ _ _ _ P1) as (R1 & R2).
    assert (P2 : cper A (cenv_shift tau rho) (dscons (dend bb) (dscons q (dcomp tau delta)))
      (cpapp (comp_shift tau (ceval b rho delta)) (dend bb))
      (ceval (tend bb a0 a1) (cenv_shift tau rho) (dscons q (dcomp tau delta)))).
    { refine (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) _ (comp_eq_refl _) _ R1
        (creg_eval _ _ _ G1) P1).
      - intros [| n]; [reflexivity | apply Q].
      - apply comp_eq_eval; [apply ceenv_refl | exact Q]. }
    destruct (cteq_end bb _ _ _ _ _ _ _ _ _ _ (HL tau q)) as (T1 & _).
    exact (cper_sym _ _ _ _ _ _ _ _ T1 P2). }
  destruct H as [Ha | [Hw | Hw]]; [| exact (End false Hw) | exact (End true Hw)].
  assert (He : entails [] (csubst E (cshift (cshift a))))
    by (apply InstanceLaws.sat_entails_nil; rewrite !sat_cshift; exact Ha).
  apply (cper_l_ccof _ _ _ (ceval (papp (tm_dsubst dins1 t) (dvar 1)) (cenv_shift tau rho) E));
    [exact G1 | apply creg_eval, G1 | apply ccof_sym, ccof_split_l; [exact G1 | exact He] |].
  apply (cper_swap _ _ _ _ _ _ _ G1).
  apply cper_l_papp_ins1; [exact G1 | exact G1 |].
  apply cper_r_base; [exact G1 | exact G |].
  exact (cper_path_line _ _ _ _ _ _ _ w G1 (Htb tau Ha)).
Qed.

(** * The composition under [Λx] *)

(** The predicate at the line, with its two dimensions exchanged, at
    the shifted environments, over each dimension of the path. *)
Hypothesis IH : forall sigma y, ckan_at X (ty_dsubst dswap A') (cenv_shift sigma rho)
  (cenv_shift sigma rho') (dscons y (dcomp sigma delta)).

(** The premises of the composition under [Λx] hold at every stage
    and dimension, so the predicate at the line applies to it. *)
Lemma inner sigma y :
  let D := dscons y (dcomp sigma delta) in
  let q' := dsubst (dcomp sigma delta) r' in
  let K := com X (dshift_dim r) (dshift_dim r') (com_path_cof a) (com_path_tube a0 a1 a t)
             (com_path_base b) in
  let K' := com (ty_dsubst dswap A') (dshift_dim r1) (dshift_dim r1') (com_path_cof a')
              (com_path_tube a0' a1' a' t') (com_path_base b') in
  cper X (cenv_shift sigma rho) (dscons q' D) (ceval K (cenv_shift sigma rho) D)
    (ceval K' (cenv_shift sigma rho') D) /\
  (Semantics.sat D (com_path_cof a) ->
   cper X (cenv_shift sigma rho) (dscons q' D) (ceval K (cenv_shift sigma rho) D)
     (ceval (com_path_tube a0' a1' a' t') (cenv_shift sigma rho') (dscons q' D))) /\
  (dsubst (dcomp sigma delta) r = q' ->
   cper X (cenv_shift sigma rho) (dscons q' D) (ceval K (cenv_shift sigma rho) D)
     (ceval (com_path_base b') (cenv_shift sigma rho') D)).
Proof.
  intros D q' K K'.
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  assert (Eq' : dsubst D (dshift_dim r') = q') by apply dsubst_dscons_shift.
  assert (Eq : dsubst D (dshift_dim r) = dsubst (dcomp sigma delta) r) by apply dsubst_dscons_shift.
  pose proof (IH sigma y (dshift_dim r) (dshift_dim r1) (dshift_dim r') (dshift_dim r1')
    (com_path_cof a) (com_path_cof a') (com_path_tube a0 a1 a t) (com_path_tube a0' a1' a' t')
    (com_path_base b) (com_path_base b')) as P; fold D in P.
  rewrite Eq', Eq in P; apply P; clear P.
  - unfold D; rewrite !dsubst_dscons_shift, !dsubst_dcomp, Er; reflexivity.
  - unfold D, q'; rewrite !dsubst_dscons_shift, !dsubst_dcomp, Er'; reflexivity.
  - intros sigma2; unfold com_path_cof; cbn [Semantics.sat]; unfold D.
    pose proof (InstanceLaws.sat_line_stage sigma2 sigma y delta a).
    pose proof (InstanceLaws.sat_line_stage sigma2 sigma y delta a').
    pose proof (Ea (dcomp sigma2 sigma)); tauto.
  - intros sigma2 z.
    assert (Gt : cereg (cenv_shift (dcomp sigma2 sigma) rho)) by cregs.
    assert (Gt' : cereg (cenv_shift (dcomp sigma2 sigma) rho')) by cregs.
    assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
    assert (G2' : cereg (cenv_shift sigma2 (cenv_shift sigma rho'))) by cregs.
    pose proof (cteq_path_line _ _ _ _ _ _ _ _ _ _ (dsubst sigma2 y) Gt Gt'
      (HL (dcomp sigma2 sigma) z)) as T.
    apply (cteq_swap _ _ _ _ _ _ _ Gt Gt') in T.
    assert (Q := seq_line_stage sigma2 sigma y z delta).
    exact (cteq_ext X _ _ _ _ _ _ _ _ _ Gt G2 Gt' G2' (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Q
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) Q T).
  - unfold D; apply (cper_swap _ _ _ _ _ _ _ G1).
    apply cper_l_base; [exact G1 | exact G |]; apply cper_r_base; [exact G1 | exact G' |].
    pose proof (proj1 (proj2 (proj2 Hb)) sigma y) as P.
    destruct (cper_reg _ _ _ _ _ P) as (R & R').
    refine (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) _ (comp_eq_refl _) (comp_eq_refl _) R R' P).
    intros [| [| n]]; [reflexivity | symmetry; apply dsubst_dcomp | reflexivity].
  - intros sigma2 z Hs.
    assert (H : Semantics.sat (dcomp (dcomp sigma2 sigma) delta) a \/
                dsubst sigma2 y = d0 \/ dsubst sigma2 y = d1)
      by (unfold com_path_cof in Hs; cbn [Semantics.sat] in Hs; unfold D in Hs;
          rewrite InstanceLaws.sat_line_stage in Hs; exact Hs).
    pose proof (tube_rel (dcomp sigma2 sigma) z (dsubst sigma2 y) H) as P; cbv zeta in P.
    assert (Gt : cereg (cenv_shift (dcomp sigma2 sigma) rho)) by cregs.
    assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
    assert (Q := seq_line_stage sigma2 sigma y z delta).
    unfold ctube, D.
    refine (cper_ext X _ _ _ _ _ _ _ _ Gt G2 (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Q _ _ _ _ P).
    all: try (apply creg_eval; cregs).
    all: apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp; assumption | exact Q].
  - intros sigma2 Hs.
    assert (H : Semantics.sat (dcomp (dcomp sigma2 sigma) delta) a \/
                dsubst sigma2 y = d0 \/ dsubst sigma2 y = d1)
      by (unfold com_path_cof in Hs; cbn [Semantics.sat] in Hs; unfold D in Hs;
          rewrite InstanceLaws.sat_line_stage in Hs; exact Hs).
    pose proof (adj_rel (dcomp sigma2 sigma) (dsubst sigma2 y) H) as P; cbv zeta in P.
    assert (Eqq : dsubst (dcomp sigma2 D) (dshift_dim r) = dsubst (dcomp (dcomp sigma2 sigma) delta) r)
      by (unfold D; rewrite !dsubst_dcomp, dsubst_dscons_shift, !dsubst_dcomp; reflexivity).
    rewrite Eqq; unfold ctube, D.
    assert (Gt : cereg (cenv_shift (dcomp sigma2 sigma) rho)) by cregs.
    assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
    assert (Q := seq_line_stage sigma2 sigma y (dsubst (dcomp (dcomp sigma2 sigma) delta) r) delta).
    assert (Q1 := seq_line sigma2 sigma delta y _ eq_refl).
    refine (cper_ext X _ _ _ _ _ _ _ _ Gt G2 (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Q _ _ _ _ P).
    + apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | exact Q].
    + apply (comp_eq_shift_eval _ _ _ _ _ _ G Q1).
    + apply creg_eval, G2.
    + apply creg_shift, creg_eval, G1.
Qed.

(** * The path *)

(** A relation of the body of [Λx] at [s] is one of the path applied
    at [s]. *)
Lemma lift_line u env sigma s R : cereg env ->
  cper X (cenv_shift sigma rho)
    (dscons (dsubst (dcomp sigma delta) r') (dscons s (dcomp sigma delta)))
    (ceval u (cenv_shift sigma env) (dscons s (dcomp sigma delta))) R ->
  cper A (cenv_shift sigma rho) (dscons s (dcomp sigma (dscons (dsubst delta r') delta)))
    (cpapp (comp_shift sigma (ceval (plam u) env delta)) s) R.
Proof.
  intros Ge P; assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  apply (cper_swap A _ _ _ _ _ _ G1) in P.
  pose proof (cper_l_plam _ _ _ _ _ _ _ _ _ G1 Ge P) as P1.
  destruct (cper_reg _ _ _ _ _ P1) as (R1 & R2).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_dscons_dcomp_dsubst sigma s delta r')
    (comp_eq_refl _) (comp_eq_refl _) R1 R2 P1).
Qed.

(** The same at an endpoint, read at the identity. *)
Lemma end_conv bb u env : cereg env ->
  cper X (cenv_shift dvar rho)
    (dscons (dsubst (dcomp dvar delta) r') (dscons (dend bb) (dcomp dvar delta)))
    (ceval u (cenv_shift dvar env) (dscons (dend bb) (dcomp dvar delta)))
    (ceval (tend bb a0 a1) (cenv_shift dvar rho)
       (dscons (dsubst (dcomp dvar delta) r') (dcomp dvar delta))) ->
  cper A rho (dscons (dend bb) (dscons (dsubst delta r') delta))
    (cpapp (ceval (plam u) env delta) (dend bb))
    (ceval (tend bb a0 a1) rho (dscons (dsubst delta r') delta)).
Proof.
  intros Ge P; pose proof (lift_line _ _ dvar (dend bb) _ Ge P) as P1.
  assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
  refine (cper_ext _ _ _ _ _ _ _ _ _ G1 G (ceenv_shift_id _ G) _ _ _ _ _ P1).
  - intros [| n]; [reflexivity | apply (dcomp_id_l _ n)].
  - apply comp_eq_papp, comp_eq_shift_id, creg_eval, Ge.
  - apply comp_eq_eval; [apply ceenv_shift_id, G |].
    intros [| n]; [cbn; rewrite dsubst_dcomp; apply dsubst_id | apply (dcomp_id_l _ n)].
  - apply creg_papp, creg_eval, Ge.
  - apply creg_eval, G.
Qed.

(** The line of the path type is equal to itself at a stage. *)
Lemma line_teq sigma z w :
  cteq X (cenv_shift sigma rho) (dscons z (dscons w (dcomp sigma delta)))
    X (cenv_shift sigma rho) (dscons z (dscons w (dcomp sigma delta))).
Proof.
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  pose proof (cteq_path_line _ _ _ _ _ _ _ _ _ _ w G1 G1' (HL sigma z)) as T.
  apply (cteq_swap _ _ _ _ _ _ _ G1 G1); exact (cteq_refl _ _ _ _ _ _ T).
Qed.

(** The path types at the identity. *)
Lemma path_teq x :
  cteq (TPath A a0 a1) rho (dscons x delta) (TPath A' a0' a1') rho' (dscons x delta).
Proof.
  refine (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (cereg_shift _ _ G') G'
    (ceenv_shift_id _ G) _ (ceenv_shift_id _ G') _ (HL dvar x));
    intros [| n]; [reflexivity | apply (dcomp_id_l delta n) | reflexivity | apply (dcomp_id_l delta n)].
Qed.

Let K := com X (dshift_dim r) (dshift_dim r') (com_path_cof a) (com_path_tube a0 a1 a t)
  (com_path_base b).
Let K' := com (ty_dsubst dswap A') (dshift_dim r1) (dshift_dim r1') (com_path_cof a')
  (com_path_tube a0' a1' a' t') (com_path_base b').

(** Both paths have the endpoints of the left path type. *)
Lemma path_end bb :
  cper A rho (dscons (dend bb) (dscons (dsubst delta r') delta))
    (cpapp (ceval (plam K) rho delta) (dend bb))
    (ceval (tend bb a0 a1) rho (dscons (dsubst delta r') delta)) /\
  cper A rho (dscons (dend bb) (dscons (dsubst delta r') delta))
    (cpapp (ceval (plam K') rho' delta) (dend bb))
    (ceval (tend bb a0 a1) rho (dscons (dsubst delta r') delta)).
Proof.
  destruct (inner dvar (dend bb)) as (P1 & P2 & _); cbv zeta in P1, P2.
  assert (Hc : Semantics.sat (dscons (dend bb) (dcomp dvar delta)) (com_path_cof a))
    by (unfold com_path_cof; destruct bb; cbn; auto).
  specialize (P2 Hc).
  destruct (tube_end_both bb dvar (dsubst (dcomp dvar delta) r')) as (_ & T2).
  destruct (end_ref bb dvar (dsubst (dcomp dvar delta) r')) as (T & _).
  pose proof (cper_trans _ _ _ _ _ _ _ _ _ T P2 T2) as L.
  split; [exact (end_conv bb _ _ G L) |].
  exact (end_conv bb _ _ G' (cper_trans _ _ _ _ _ _ _ _ _ T (cper_sym _ _ _ _ _ _ _ _ T P1) L)).
Qed.

(** The lines of the two paths are related. *)
Lemma path_line sigma s :
  cper A (cenv_shift sigma rho) (dscons s (dcomp sigma (dscons (dsubst delta r') delta)))
    (cpapp (comp_shift sigma (ceval (plam K) rho delta)) s)
    (cpapp (comp_shift sigma (ceval (plam K') rho' delta)) s).
Proof.
  destruct (inner sigma s) as (P1 & _); cbv zeta in P1.
  apply lift_line; [exact G |].
  apply cper_r_plam; [cregs | exact G' | exact P1].
Qed.

(** The two paths are related. *)
Lemma path_cong :
  cper (TPath A a0 a1) rho (dscons (dsubst delta r') delta)
    (ceval (plam K) rho delta) (ceval (plam K') rho' delta).
Proof.
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  split; [intros sigma s; apply path_line |].
  destruct (path_end false) as (E0 & E0'); destruct (path_end true) as (E1 & E1').
  split; [exact E0 |]; split; [exact E0' |]; split; [exact E1 | exact E1'].
Qed.

(** Where [α] holds, the left path agrees with the right tube at the
    target. *)
Lemma path_tube : Semantics.sat delta a ->
  cper (TPath A a0 a1) rho (dscons (dsubst delta r') delta)
    (ceval (plam K) rho delta) (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros Ha.
  apply (cper_path_of_line _ _ _ A' a0' a1' _ _ rho' (dscons (dsubst delta r') delta)
    _ (ceval (plam K') rho' delta)); [exact G | apply path_teq | exact path_cong
                                      | apply creg_eval, G' |].
  intros sigma s.
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  pose proof (sat_mono _ sigma _ Ha) as Hs; change (Semantics.sat (dcomp sigma delta) a) in Hs.
  pose proof (proj1 (Ea sigma) Hs) as Hs'.
  apply lift_line; [exact G |].
  destruct (inner sigma s) as (_ & P2 & _); cbv zeta in P2.
  assert (Hc : Semantics.sat (dscons s (dcomp sigma delta)) (com_path_cof a))
    by (unfold com_path_cof; cbn [Semantics.sat]; left; apply sat_cshift, Hs).
  specialize (P2 Hc).
  set (q' := dsubst (dcomp sigma delta) r') in *.
  pose proof (Ht sigma q' Hs) as P; unfold ctube in P.
  pose proof (HL sigma q') as TP.
  pose proof (cper_refl _ _ _ _ _ _ _ _ TP (cper_sym _ _ _ _ _ _ _ _ TP P)) as S.
  pose proof (cper_path_line _ _ _ _ _ _ _ s G1 S) as S1.
  pose proof (cper_l_papp_ins1 _ _ _ _ _ _ _ _ _ G1 G1' S1) as S2.
  apply (cper_swap A _ _ _ _ _ _ G1) in S2.
  assert (He : entails [] (csubst (dscons q' (dscons s (dcomp sigma delta))) (cshift (cshift a'))))
    by (apply InstanceLaws.sat_entails_nil; rewrite !sat_cshift; exact Hs').
  apply (cper_l_ccof _ _ _ _ (ceval (com_path_tube a0' a1' a' t') (cenv_shift sigma rho')
    (dscons q' (dscons s (dcomp sigma delta))))) in S2;
    [| exact G1 | apply creg_eval, G1' | apply ccof_sym, ccof_split_l; [exact G1' | exact He]].
  pose proof (cper_trans _ _ _ _ _ _ _ _ _ (line_teq sigma q' s) P2 S2) as P3.
  refine (cper_r_eq _ _ _ _ _ _ G1 _ _ P3).
  - apply creg_papp, creg_shift, creg_eval, G'.
  - apply comp_eq_papp.
    eapply comp_eq_trans; [| apply comp_eq_sym, comp_eq_eval_shift, G'].
    apply comp_eq_eval; [apply ceenv_refl |].
    intros [| n]; [apply dsubst_dcomp | reflexivity].
Qed.

(** Where the composition is constant, the left path agrees with the
    right base. *)
Lemma path_base : dsubst delta r = dsubst delta r' ->
  cper (TPath A a0 a1) rho (dscons (dsubst delta r') delta)
    (ceval (plam K) rho delta) (ceval b' rho' delta).
Proof.
  intros Hr.
  apply (cper_path_of_line _ _ _ A' a0' a1' _ _ rho' (dscons (dsubst delta r') delta)
    _ (ceval (plam K') rho' delta)); [exact G | apply path_teq | exact path_cong
                                      | apply creg_eval, G' |].
  intros sigma s.
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  apply lift_line; [exact G |].
  destruct (inner sigma s) as (_ & _ & P3); cbv zeta in P3.
  specialize (P3 ltac:(rewrite !dsubst_dcomp, Hr; reflexivity)).
  pose proof Hb as P; rewrite Hr in P.
  pose proof (path_teq (dsubst delta r')) as TP.
  pose proof (cper_refl _ _ _ _ _ _ _ _ TP (cper_sym _ _ _ _ _ _ _ _ TP P)) as S.
  pose proof (proj1 (proj2 (proj2 S)) sigma s) as S1.
  destruct (cper_reg _ _ _ _ _ S1) as (R1 & R2).
  pose proof (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _)
    (fun n => eq_sym (seq_dscons_dcomp_dsubst sigma s delta r' n)) (comp_eq_refl _) (comp_eq_refl _) R1 R2 S1) as S2.
  apply (cper_swap A _ _ _ _ _ _ G1) in S2.
  pose proof (cper_l_base _ _ _ _ _ _ _ _ _ G1 G' S2) as S3.
  exact (cper_trans _ _ _ _ _ _ _ _ _ (line_teq sigma _ s) P3 S3).
Qed.

(** The predicate at the path type, for these premises. *)
Lemma path_kan :
  cper (TPath A a0 a1) rho (dscons (dsubst delta r') delta)
    (ceval (com (TPath A a0 a1) r r' a t b) rho delta)
    (ceval (com (TPath A' a0' a1') r1 r1' a' t' b') rho' delta) /\
  (Semantics.sat delta a -> cper (TPath A a0 a1) rho (dscons (dsubst delta r') delta)
     (ceval (com (TPath A a0 a1) r r' a t b) rho delta)
     (ceval t' rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper (TPath A a0 a1) rho (dscons (dsubst delta r') delta)
     (ceval (com (TPath A a0 a1) r r' a t b) rho delta) (ceval b' rho' delta)).
Proof.
  pose proof (ccof_com_path A a0 a1 r r' a t b rho delta G) as C.
  pose proof (ccof_com_path A' a0' a1' r1 r1' a' t' b' rho' delta G') as C'.
  rewrite com_path_parts in C, C'; fold K in C; fold K' in C'.
  assert (R : creg (ceval (com (TPath A a0 a1) r r' a t b) rho delta)) by (apply creg_eval, G).
  split; [| split].
  - apply (cper_l_ccof _ _ _ _ _ _ G R (ccof_sym _ _ C)).
    apply (cper_r_ccof _ _ _ _ _ _ G ltac:(apply creg_eval, G') (ccof_sym _ _ C')).
    exact path_cong.
  - intros Ha; exact (cper_l_ccof _ _ _ _ _ _ G R (ccof_sym _ _ C) (path_tube Ha)).
  - intros Hr; exact (cper_l_ccof _ _ _ _ _ _ G R (ccof_sym _ _ C) (path_base Hr)).
Qed.

End Path.

(** The predicate at a path type follows from it at the line, with
    the two dimensions exchanged, at the shifted environments. *)
Theorem ckan_at_path A A' a0 a1 a0' a1' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma y, ckan_at (ty_dsubst dswap A) (ty_dsubst dswap A') (cenv_shift sigma rho)
     (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  ckan_at (TPath A a0 a1) (TPath A' a0' a1') rho rho' delta.
Proof.
  intros G G' IH r r1 r' r1' a a' t t' b b' Er Er' Ea HL Hb Ht Htb.
  exact (path_kan A A' a0 a1 a0' a1' r r1 r' r1' a a' t t' b b' rho rho' delta
    G G' Er Er' Ea HL Hb Ht Htb IH).
Qed.

Theorem ckan_path A a0 a1 : ckan (ty_dsubst dswap A) -> ckan (TPath A a0 a1).
Proof.
  intros IH A''; induction A'' as [| | | A' IHA' a0' a1' | c T IHT f B IHB |];
    intros rho rho' delta G G'.
  1-3, 6: intros r r1 r' r1' a a' t t' b b' Er Er' Ea HL; exfalso; exact (HL dvar d0).
  - apply ckan_at_path; [exact G | exact G' |]; intros sigma y; apply IH; cregs.
  - destruct (decide [] (csubst delta (call c))) eqn:Hc;
      [exact (ckan_at_glue_r _ _ _ _ _ _ _ _ G G' Hc (IHT _ _ _ G G')) |].
    exact (ckan_at_glue_off (TPath A a0 a1) _ _ _ _ _ _ _ I Hc).
Qed.

(** * Examples *)

(** Compositions at a path type in [bool] satisfy the predicate. *)
Example ckan_path_bool a0 a1 : ckan (TPath TBool a0 a1).
Proof. apply ckan_path, ckan_bool. Qed.
