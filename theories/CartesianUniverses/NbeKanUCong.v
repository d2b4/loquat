(** The congruence clause of the Kan predicate of C4's completeness
    model at a universe (C4's Norm, part (n3d8g7c4b3b2),
    docs/plans/c4-norm.md): from NbeKanUHyps.v's bundle [cuhyps], two
    [com_u] codes are related at [TU j] ([urel_com_u]), by
    NbeGlueCodes.v's [urel_cglue]. Their cofibrations [α ∨ r = r']
    hold at the same stages ([cuhyps_decide]); where they hold, the
    parts, splits of the tubes at the target and the bases, are related
    as the compositions are, which NbeKanU.v's boundary clauses relate
    ([cuhyps_part]); the Glue types are equal by NbeGlueStages.v, with
    [cuhyps_fun] for the functions of the equivalences
    ([cuhyps_glue]); and the codes read back alike, as their parts on
    the cofibration and from their bases off it ([cuhyps_urb]). The
    codes' Kan clauses, which the relation asks since part
    (n3d8g7c5b2b2b), are hypotheses ([cuhyps_kan]), and so are their
    equivalences related where the cofibration holds, which
    [teq_glue] asks since part (n3d8h2c1b2) ([cuhyps_equiv]).

    Source: Written here, after NbeSemCodesGlue.v's [csem_cglue],
    whose premises at a substitution become the bundle's facts at every
    renaming and stage. The paper's [com_U] is a Glue type
    (Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.12,
    p. 450), so its congruence is that of Glue types.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerShift, CartesianInterval.Faces, CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianInterval.FacesCanon,
    CartesianUniverses.ComU, CartesianUniverses.NbeKanUHyps, CartesianUniverses.NbeKanU,
    CartesianUniverses.NbeGlueStages, CartesianUniverses.NbeGlueCodes,
    CartesianUniverses.NbeSemCodesGlue, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeDecode, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbeSemCodesPi, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Faces Decision InstanceLaws StageDecisions.
From Loquat.CartesianInterval Require FacesCanon.
From Loquat.CartesianUniverses Require Import NbePerShift ComU NbeKanU NbeGlueStages NbeGlueCodes NbeSemCodesGlue
  NbeSemDsubst NbeDecode NbePerLaws NbeSemCodesPi.
From Loquat.CartesianUniverses Require Export NbeKanUHyps.
Import ListNotations.

(** * The cofibrations and the parts *)

Lemma sat_dvar_iff D c : Semantics.sat (dcomp dvar D) c <-> Semantics.sat D c.
Proof. rewrite <- !decide_csubst, (csubst_seq _ _ c (dcomp_id_l D)); reflexivity. Qed.

(** The relation at a universe is symmetric and transitive across
    environments and stages. *)
Lemma cper_univ_sym_at j E D rho1 d1 x y : cereg E -> cper (TU j) rho1 d1 x y -> cper (TU j) E D y x.
Proof. intros GE P; apply cper_sym; [exact GE | exact (cper_univ_move _ _ _ E D _ _ P)]. Qed.

Lemma cper_univ_trans_at j E D rho1 d1 rho2 d2 x y z : cereg E ->
  cper (TU j) rho1 d1 x y -> cper (TU j) rho2 d2 y z -> cper (TU j) E D x z.
Proof.
  intros GE P Q; exact (cper_trans _ _ _ _ _ _ GE (cper_univ_move _ _ _ E D _ _ P) (cper_univ_move _ _ _ E D _ _ Q)).
Qed.

Section Part.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis H : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta.

(** The cofibrations hold at the same stages. *)
Lemma cuhyps_sat sigma :
  Semantics.sat (dcomp sigma delta) (cor a (ceq r r')) <-> Semantics.sat (dcomp sigma delta) (cor a' (ceq r1 r1')).
Proof.
  destruct H as (Er & Er' & Ea & _); cbn [Semantics.sat]; rewrite !dsubst_dcomp, Er, Er', (Ea sigma); reflexivity.
Qed.

Lemma cuhyps_decide sigma :
  decide [] (csubst (dcomp sigma delta) (cor a (ceq r r')))
  = decide [] (csubst (dcomp sigma delta) (cor a' (ceq r1 r1'))).
Proof.
  pose proof (cuhyps_sat sigma) as S.
  destruct (decide [] (csubst (dcomp sigma delta) (cor a (ceq r r')))) eqn:E1,
    (decide [] (csubst (dcomp sigma delta) (cor a' (ceq r1 r1')))) eqn:E2; try reflexivity.
  - apply decide_csubst, S, decide_csubst in E1; congruence.
  - apply decide_csubst, S, decide_csubst in E2; congruence.
Qed.

(** Where the cofibration holds, the parts are related at the
    universe. *)
Lemma cuhyps_part : Semantics.sat delta (cor a (ceq r r')) ->
  cper (TU j) rho delta (ceval (tsplit a (tm_dsubst1 r' t) (ceq r r') b) rho delta)
    (ceval (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b') rho' delta).
Proof.
  intros Hc.
  assert (Hc' : Semantics.sat delta (cor a' (ceq r1 r1')))
    by exact (proj1 (sat_dvar_iff _ _) (proj1 (cuhyps_sat dvar) (proj2 (sat_dvar_iff _ _) Hc))).
  destruct H as (Er & Er' & Ea & Hb & Ht & Htb & _).
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') (ccof_com_u_part j r r' a t b rho delta G Hc)
            (ccof_com_u_part j r1 r1' a' t' b' rho' delta G' Hc') _).
  destruct Hc as [Ha | Err].
  - assert (Ha' : Semantics.sat delta a')
      by exact (proj1 (sat_dvar_iff _ _) (proj1 (Ea dvar) (proj2 (sat_dvar_iff _ _) Ha))).
    assert (Ht' : forall sigma x, Semantics.sat (dcomp sigma delta) a' ->
              cper (TU j) (cenv_shift sigma rho') (dscons x (dcomp sigma delta))
                (ctube t' rho' delta sigma x) (ctube t' rho' delta sigma x)).
    { intros sigma x Hs; apply Ea in Hs.
      exact (cper_univ_trans_at _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G')
               (cper_univ_sym_at _ rho delta _ _ _ _ G (Ht sigma x Hs)) (Ht sigma x Hs)). }
    pose proof (cper_com_u_tube j r r' a t t' b rho rho' delta G G' Ht Ha) as X.
    pose proof (cper_com_u_tube j r1 r1' a' t' t' b' rho' rho' delta G' G' Ht' Ha') as X'.
    rewrite <- Er' in X'.
    exact (cper_univ_trans_at _ _ _ _ _ _ _ _ _ _ G X (cper_univ_sym_at _ rho delta _ _ _ _ G X')).
  - assert (Err1 : dsubst delta r1 = dsubst delta r1') by (cbn [Semantics.sat] in Err; congruence).
    pose proof (cper_com_u_refl j r r' a t b b' rho rho' delta G G' Hb Htb Err) as X.
    assert (Hb' : cper (TU j) rho' (dscons (dsubst delta r1) delta) (ceval b' rho' delta) (ceval b' rho' delta))
      by exact (cper_univ_trans_at _ _ _ _ _ _ _ _ _ _ G' (cper_univ_sym_at _ rho delta _ _ _ _ G Hb) Hb).
    assert (Htb' : forall sigma, Semantics.sat (dcomp sigma delta) a' ->
              cper (TU j) (cenv_shift sigma rho') (dscons (dsubst (dcomp sigma delta) r1) (dcomp sigma delta))
                (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r1)) (comp_shift sigma (ceval b' rho' delta))).
    { intros sigma Hs; apply Ea in Hs.
      assert (Q : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r1) by (rewrite !dsubst_dcomp, Er; reflexivity).
      pose proof (Ht sigma (dsubst (dcomp sigma delta) r1) Hs) as T1.
      pose proof (Htb sigma Hs) as Tb; rewrite Q in Tb.
      pose proof (cper_shift _ _ _ _ _ sigma G Hb) as B.
      refine (cper_univ_trans_at _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G') (cper_univ_sym_at _ rho delta _ _ _ _ G T1) _).
      exact (cper_univ_trans_at _ rho delta _ _ _ _ _ _ _ G Tb B). }
    pose proof (cper_com_u_refl j r1 r1' a' t' b' b' rho' rho' delta G' G' Hb' Htb' Err1) as X'.
    rewrite <- Er' in X'.
    exact (cper_univ_trans_at _ _ _ _ _ _ _ _ _ _ G X (cper_univ_sym_at _ rho delta _ _ _ _ G X')).
Qed.

(** The bases' decodings are equal. *)
Lemma cuhyps_base : cteq j (TEl b) rho delta (TEl b') rho' delta.
Proof.
  destruct H as (_ & _ & _ & Hb & _).
  exact (teq_decode_urel _ _ _ _ _ _ _ G G' (proj1 (cper_univ_iff _ _ _ _ _) Hb)).
Qed.

End Part.

(** * The Glue types and the readbacks *)

Section Stage.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis H : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta.

Local Notation C := (cor a (ceq r r')).
Local Notation C' := (cor a' (ceq r1 r1')).
Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).
Local Notation P' := (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b').
Local Notation F := (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b))).
Local Notation F' := (tsplit a' (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) (ceq r1 r1') (id_equiv (TEl b'))).

Let Hs sigma := cuhyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' H.
Let Gs sigma := cereg_shift sigma _ G.
Let Gs' sigma := cereg_shift sigma _ G'.

(** The facts of NbeGlueStages.v at the closure. *)
Lemma cuhyps_stage : cglue_stage_at j C (TEl P) F (TEl b) C' (TEl P') F' rho delta rho'.
Proof.
  split; [exact (cuhyps_decide _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) | split].
  - intros sigma Ds; apply teq_decode_urel; [exact (Gs sigma) | exact (Gs' sigma) |].
    apply (cper_univ_iff j (cenv_shift sigma rho) (dcomp sigma delta)).
    exact (cuhyps_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs sigma) (Gs' sigma) (Hs sigma) (proj1 (decide_csubst _ _) Ds)).
  - intros sigma Ds x x' X.
    exact (cuhyps_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs sigma) (Gs' sigma) x x' (Hs sigma) (proj1 (decide_csubst _ _) Ds) X).
Qed.

End Stage.

Section Glue.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis H : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta.

Local Notation C := (cor a (ceq r r')).
Local Notation C' := (cor a' (ceq r1 r1')).
Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).
Local Notation P' := (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b').
Local Notation F := (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b))).
Local Notation F' := (tsplit a' (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) (ceq r1 r1') (id_equiv (TEl b'))).

Hypothesis HE : cglue_equiv_at j C (TEl P) F (TEl b) (TEl P') F' (TEl b') rho delta rho'.

Let Hs sigma := cuhyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' H.
Let Gs sigma := cereg_shift sigma _ G.
Let Gs' sigma := cereg_shift sigma _ G'.

(** The Glue types are equal, given the equivalences related where
    the cofibration holds. *)
Lemma cuhyps_glue : cteq j (TGlue C (TEl P) F (TEl b)) rho delta (TGlue C' (TEl P') F' (TEl b')) rho' delta.
Proof.
  rewrite <- (Nat.max_id j).
  assert (D0 : decide [] (csubst delta C) = decide [] (csubst delta C')).
  { pose proof (cuhyps_decide _ _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar) as D.
    rewrite !(csubst_seq _ _ _ (dcomp_id_l delta)) in D; exact D. }
  destruct (decide [] (csubst delta C)) eqn:Ed.
  - apply cteq_glue_on_intro; [exact G | exact Ed | exact (eq_sym D0) |].
    apply teq_decode_urel; [exact G | exact G' |].
    apply (cper_univ_iff j rho delta).
    exact (cuhyps_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H (proj1 (decide_csubst _ _) Ed)).
  - apply cteq_glue_off; [exact G | exact G' | exact Ed | | | | exact (cuhyps_stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H)
                         | rewrite Nat.max_id; exact HE].
    + intros sigma; exact (cuhyps_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs sigma) (Gs' sigma) (Hs sigma)).
    + exact (cuhyps_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H).
    + intros sigma; exact (cuhyps_stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs sigma) (Gs' sigma) (Hs sigma)).
Qed.

(** The codes read back alike: as their parts on the cofibration, and
    off it from their parts at its faces, their equivalences and their
    bases. *)
Lemma cuhyps_urb :
  cteq j (TGlue C (TEl P) F (TEl b)) (cenv_shift dvar rho) (dcomp dvar delta)
    (TGlue C' (TEl P') F' (TEl b')) (cenv_shift dvar rho') (dcomp dvar delta) ->
  exists u,
  urb j (ceval (com_u r r' a t b) rho delta) u /\ urb j (ceval (com_u r1 r1' a' t' b') rho' delta) u.
Proof.
  intros HA; unfold com_u.
  apply urb_cglue_of; [exact G | exact G' | exact (cuhyps_decide _ _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar)
                      | exact (cuhyps_decide _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hs dvar)) | | | | exact HA].
  - intros Ed.
    pose proof (cuhyps_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H
                  (proj1 (sat_dvar_iff _ _) (proj1 (decide_csubst _ _) Ed))) as U.
    apply cper_univ_iff in U; destruct U as (_ & U & _).
    exact (urb_rel_id _ _ _ (creg_eval _ _ _ G) (creg_eval _ _ _ G') U).
  - intros e He.
    assert (Ee : decide [] (csubst (dcomp (face_mgu e) (dcomp dvar delta)) C) = true)
      by exact (proj2 (FacesCanon.decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He)).
    pose proof (cereg_shift (face_mgu e) _ (Gs dvar)) as G2.
    pose proof (cereg_shift (face_mgu e) _ (Gs' dvar)) as G2'.
    pose proof (cuhyps_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G2 G2'
                  (cuhyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ (face_mgu e) (Gs dvar) (Gs' dvar) (Hs dvar))
                  (proj1 (decide_csubst _ _) Ee)) as U.
    apply cper_univ_iff in U; destruct U as (_ & U & _).
    exact (urb_rel_id _ _ _ (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') U).
  - destruct (Hs dvar) as (_ & _ & _ & Hb & _).
    apply cper_univ_iff in Hb; destruct Hb as (_ & U & _).
    exact (urb_rel_id _ _ _ (creg_eval _ _ _ (Gs dvar)) (creg_eval _ _ _ (Gs' dvar)) U).
Qed.

End Glue.

(** * The congruence *)

(** [cuhyps_equiv j r r1 r' r1' a a' t t' b b' ρ ρ' δ]: the
    equivalences of the two [com_u] codes related where the
    cofibration holds (NbeGlueStages.v's [cglue_equiv_at]), which
    [teq_glue] asks and NbeKanUEquiv.v's [cuhyps_equiv_bundle] gives
    from the bundle. *)
Definition cuhyps_equiv (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv)
  (delta : stage) : Prop :=
  cglue_equiv_at j (cor a (ceq r r')) (TEl (tsplit a (tm_dsubst1 r' t) (ceq r r') b))
    (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b))) (TEl b)
    (TEl (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b'))
    (tsplit a' (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) (ceq r1 r1') (id_equiv (TEl b'))) (TEl b')
    rho delta rho'.

(** [cuhyps_kan j ρ ρ' δ]: the Kan clauses of the two [com_u] codes of
    every bundle, which the relation at the universe asks ([urel],
    NbePer.v) and the fundamental lemma is to give, and their
    equivalences related under every renaming and shift. *)
Definition cuhyps_kan (j : nat) (rho rho' : cenv) (delta : stage) : Prop :=
  forall r r1 r' r1' a a' t t' b b', cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta ->
  ukel (teq j) (ceval (com_u r r' a t b) rho delta) /\ ukel (teq j) (ceval (com_u r1 r1' a' t' b') rho' delta) /\
  (forall xi sigma, cuhyps_equiv j r r1 r' r1' a a' t t' b b' (cenv_ren xi (cenv_shift sigma rho))
                      (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)).

(** Two [com_u] codes whose hypotheses form the bundle, that are Kan
    and whose equivalences are related, are related at the universe. *)
Theorem urel_com_u j r r1 r' r1' a a' t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta ->
  ukel (teq j) (ceval (com_u r r' a t b) rho delta) -> ukel (teq j) (ceval (com_u r1 r1' a' t' b') rho' delta) ->
  (forall xi sigma, cuhyps_equiv j r r1 r' r1' a a' t t' b b' (cenv_ren xi (cenv_shift sigma rho))
                      (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)) ->
  urel j (teq j) (ceval (com_u r r' a t b) rho delta) (ceval (com_u r1 r1' a' t' b') rho' delta).
Proof.
  intros G G' H K K' HE.
  pose proof (fun xi sigma => cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' xi sigma H) as Hm.
  pose proof (fun xi sigma => cereg_ren xi _ (cereg_shift sigma _ G)) as Gs.
  pose proof (fun xi sigma => cereg_ren xi _ (cereg_shift sigma _ G')) as Gs'.
  unfold com_u at 1 2; apply (urel_cglue j _ _ _ _ _ _ _ _ rho rho' delta G G').
  - exact (cuhyps_decide _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - intros xi sigma Ds; apply (cper_univ_iff j rho delta).
    apply (cper_univ_move _ (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)).
    exact (cuhyps_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs xi sigma) (Gs' xi sigma) (Hm xi sigma)
             (proj1 (decide_csubst _ _) Ds)).
  - intros xi sigma; exact (cuhyps_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs xi sigma) (Gs' xi sigma) (Hm xi sigma) (HE xi sigma)).
  - intros xi sigma.
    destruct (cuhyps_urb _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs xi sigma) (Gs' xi sigma) (Hm xi sigma))
      as (u & U & U').
    { destruct (cuhyps_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs xi sigma) (Gs' xi sigma) (Hm xi sigma) (HE xi sigma))
        as (R & D).
      destruct (teq_shift j (uels j) (fun i _ => uels_creg j i) (fun i Hi => proj1 (uels_laws j i Hi))
                  (fun i Hi => proj2 (uels_laws j i Hi)) (fun i _ => uels_shift j i)
                  _ _ _ _ _ _ _ D (Gs xi sigma) (Gs' xi sigma) dvar) as (R' & D' & _).
      exists R'; exact D'. }
    exists u; split.
    + eapply urb_eq; [apply (cmono_at xi sigma), creg_eval, G | apply comp_eq_sym, comp_eq_eval_kripke, G | exact U].
    + eapply urb_eq; [apply (cmono_at xi sigma), creg_eval, G' | apply comp_eq_sym, comp_eq_eval_kripke, G' | exact U'].
  - exact K.
  - exact K'.
Qed.
