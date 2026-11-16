(** The Kan predicate of C5's gluing family at an identity type
    ([gkan_id]), given the predicate at the line of its path type at
    every later stage of the environment of a composition's paths
    ([gid_path_kan]). Along a trivial direction and on the cofibration,
    GluingKanOff.v's [gkan_of_off] glues the composition. Off both, as
    NbeKanIdNe.v's [id_kan_com] splits the completeness model: where the
    base and every consistent clause of the tube read pairs, the
    composition is [com_id]'s pair of the joined cofibration, equivalent
    to the one it reads (GluingIdCof.v's [gid_cof]), and of the
    composition at the path type, which GluingIdOut.v's [gid_out] glues
    at the line's path type and which is constant under that cofibration
    ([gkan_id_pair]); elsewhere it is GluingComIdNe.v's stuck
    composition, the reflection of a neutral ([gcom_id_ne]). An identity
    type's type and path type are glued types at every stage
    ([gid_parts_gty]). Part (n5d5c6c3d2) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanIdNe.v ([id_kan_com], the
    case split in the completeness model) and GluingKanSum.v
    ([gkan_sum], the predicate at a sum from its parts'), with a pair's
    path in place of an injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingIdOut GluingComIdNe.
From Loquat.CartesianTarget Require Import GluingIdCof NbeKanIdNe NbeComId GluingClauseSys NbeIdPart NbeKanSumNe
  Presupposition NbeSemIdJRead.
Import ListNotations.

(** * An identity type's parts glued at every stage *)

Lemma gid_parts_gty l A a0 a1 rho delta PA EA PP EP Gamma T1 t0 t1 : cereg rho -> wf_ctx [] Gamma ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s, glu l (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PP xi s) (EP xi s)) ->
  gid_parts A a0 a1 rho delta PA EA PP Gamma T1 t0 t1 ->
  gty l A rho delta Gamma T1 /\ gty l (TPath (ty_dshift A) a0 a1) rho delta Gamma (TPath (ty_dshift T1) t0 t1).
Proof.
  intros Gr W HA HP (_ & Hp & _).
  assert (Gs : forall s, cereg (cenv_shift s rho)) by (intros; apply cereg_shift, Gr).
  assert (Gi : forall s, cereg (cenv_ren (fun n => n) (cenv_shift s rho))) by (intros; apply cereg_ren, Gs).
  split; intros s; destruct (Hp s (fun n => n) (dctx s Gamma) (ren_ok_id _) (proj1 judg_dsubst _ _ W s)) as (PA0 & PP0);
    rewrite ty_ren_id in PA0, PP0.
  - exists (PA (fun n => n) s), (EA (fun n => n) s); split; [| exact PA0].
    exact (glu_ext _ _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) (HA _ s)).
  - exists (PP (fun n => n) s), (EP (fun n => n) s); split; [| exact PP0].
    exact (glu_ext _ _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) (HP _ s)).
Qed.

(** * Pairs *)

Section Pair.
Variables (l : nat) (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TId A a0 a1) rho delta Delta A' r r' a t b T Bm).

Local Notation q := (dsubst delta r).
Local Notation q' := (dsubst delta r').
Local Notation D' := (dscons q' delta).
Local Notation cc := (ceval (com (TId A a0 a1) r r' a T Bm) rho delta).
Local Notation Y := (TPath (ty_dshift A) a0 a1).

Variables (cb' : cof).
Hypotheses (Hw : cidp (ceval Bm rho delta) cb')
  (Hf : forall s x, Semantics.sat (dcomp s delta) a -> exists cf, cidp (ctube T rho delta s x) cf)
  (Er : q <> q') (Ea : decide [] (csubst delta a) = false)
  (K : forall s, gkan l (id_line delta A a0 a1) (cenv_shift s (id_env Bm T rho delta)) (dcomp s dvar)).

Theorem gkan_id_pair : gl_one l (TId A a0 a1) rho D' Delta (ty_dsubst1 q' A') (com A' q q' (csubst delta a) t b) cc.
Proof.
  destruct (gid_line_parts l A a0 a1 rho delta Delta A' r r' a t b T Bm H)
    as (L & e0 & e1 & PA & EA & PP & EP & DA & DP & QL & Hs).
  destruct (gip_clauses l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 PA PP EA EP DA DP QL Hs)
    as (c & p & Hcp).
  { assert (Ea0 : csubst (dcomp dvar delta) a = csubst delta a) by (apply csubst_ext, dcomp_id_l).
    intros C HC Ok; rewrite <- Ea0 in HC; exact (Hf _ _ (NbeStageCases.face_stage_sat a delta dvar C HC Ok)). }
  destruct (gip_base l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 PA PP EA EP DA DP QL Hs cb' Hw)
    as (cb & b0 & Hb1 & Hb2 & Eb & Eb0 & Gb).
  destruct (gid_out l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 PA PP EA EP DP QL Hs c p Hcp
    cb cb' b0 Hw Eb Eb0 Gb Ea Hf K) as (Ev & Gv & _ & Cv).
  destruct (gid_cof A a0 a1 rho delta r r' a T Bm G c cb cb' (fun C HC Ok => proj1 (Hcp C HC Ok)) Hw Hb1 Hb2 Er Ea)
    as (cf' & Hcc & J1 & J2).
  set (v := com (TPath (ty_dshift L) e0 e1) q q' (csubst delta a) (tsys p (stuck_clauses (csubst delta a))) b0) in *.
  set (J := cor (cand (csubst delta a) (csubst1 q' (tcof c (stuck_clauses (csubst delta a))))) (cand (ceq q q') cb))
    in *.
  destruct (gty_one_end _ _ _ _ _ _ q' G (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar _)) as (P & E & D & Hp).
  destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D) as (PA' & EA' & PP' & EP' & DA' & DP' & SP & SE).
  destruct (proj1 (SP _ _) Hp) as (Ty & T1 & t0 & t1 & Q & Hparts).
  exists P, E; split; [exact D |].
  apply (proj2 (SE _ _ _ _)).
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Kan.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Kan) as Hu.
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as W.
  assert (Rc : creg cc) by apply creg_eval, G.
  pose proof (ty_eq_dsubst1 [] Delta _ _ q' QL) as Q'.
  pose proof (E_conv _ _ _ _ _ _ Ev (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ Q') Q)) as Ev'.
  destruct (gid_parts_gty _ _ _ _ _ _ _ _ _ _ _ _ _ _ G W DA' DP' Hparts) as (GA & GP).
  (* The path, glued at the path type of the parts. *)
  pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ G GP Gv) as Gv1.
  split; [exact (Logic.conj Rc (Logic.conj Hu Ty)) |].
  exists T1, t0, t1; split; [exact Q | split; [exact Hparts |]].
  left; exists J, cf', v.
  split; [exact Hcc | split; [exact J1 | split; [exact J2 | split; [exact Ev' | split]]]].
  - (* constant under the joined cofibration *)
    pose proof (gl_typed _ _ _ _ _ _ _ _ Gv1) as Hp1.
    pose proof (gl_typed _ _ _ _ _ _ _ _ Gv) as Hp2.
    unfold ty_dsubst1, tm_dsubst1 in Hp2, Cv; rewrite ty_dsubst_tpath_shift in Hp2, Cv; rewrite tm_dsubst_plam_const in Cv.
    set (L' := ty_dsubst (dscons q' dvar) L) in *.
    set (e0' := tm_dsubst (dscons q' dvar) e0) in *; set (e1' := tm_dsubst (dscons q' dvar) e1) in *.
    (* The types of endpoints, and the endpoints, agree. *)
    assert (TyL : tyof A (cenv_shift dvar rho) (dscons q' (dcomp dvar delta)) Delta L').
    { pose proof (gip_tyof l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 PA PP EA DA Hs dvar q') as X.
      rewrite dctx_id in X; exact X. }
    assert (TyT : tyof A rho D' Delta T1).
    { assert (Hxi0 : ren_ok (fun n => n) (dctx dvar Delta) Delta) by (rewrite dctx_id; apply ren_ok_id).
      destruct (proj1 (proj2 Hparts) dvar _ _ Hxi0 W) as [Pa _]; rewrite ty_ren_id, ty_dsubst_id in Pa.
      exact (tyof_ext _ _ _ _ _ _ _ (ceenv_ren_id_shift _ G) (dcomp_id_l _)
        (glu_tyof _ _ _ _ _ _ _ (DA' _ dvar) (cereg_ren _ _ (cereg_shift _ _ G)) _ _ Pa)). }
    pose proof (tyof_unique _ _ _ _ _ _ _ _ G (ceenv_shift_dvar _ G) (dscons_seq _ _ _ (dcomp_id_l _)) TyT TyL) as EqA.
    pose proof (E_papp0 _ _ _ _ _ _ Hp1) as F0; pose proof (E_papp0 _ _ _ _ _ _ Hp2) as F0'.
    pose proof (E_papp1 _ _ _ _ _ _ Hp1) as F1; pose proof (E_papp1 _ _ _ _ _ _ Hp2) as F1'.
    rewrite ty_dsubst1_shift in F0, F0', F1, F1'.
    assert (E0 : tm_eq [] Delta t0 e0' L')
      by exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ F0 EqA)) F0').
    assert (E1 : tm_eq [] Delta t1 e1' L')
      by exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ F1 EqA)) F1').
    assert (EqP : ty_eq [] Delta (TPath (ty_dshift T1) t0 t1) (TPath (ty_dshift L') e0' e1')).
    { apply TE_path; [exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ EqA dshift) | |]; rewrite ty_dsubst1_shift.
      - exact (E_conv _ _ _ _ _ _ E0 (TE_sym _ _ _ _ EqA)).
      - exact (E_conv _ _ _ _ _ _ E1 (TE_sym _ _ _ _ EqA)). }
    assert (Lc : cof_le [J] []) by exact (fun _ (H : In _ []) => match H with end).
    pose proof (E_conv _ _ _ _ _ _ Cv (TE_sym _ _ _ _ (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EqP _ Lc))) as Cv'.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
      (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ E0 (TE_sym _ _ _ _ EqA))) _ Lc) as E0w.
    exact (E_trans _ _ _ _ _ _ Cv' (E_plam _ _ _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Cv')) (tm_eq_dshift _ _ _ _ _ E0w))).
  - (* glued at the path type of the parts *)
    assert (Gi : cereg (cenv_ren (fun n => n) (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, G).
    apply (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ G DP').
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ G Gi (ceenv_sym _ _ (ceenv_ren_id_shift _ G))
      (seq_sym _ _ (dcomp_id_l _)) (creg_idpath _ Rc) (comp_eq_refl _) Gv1).
Qed.

End Pair.

(** * The predicate at an identity type *)

(** What the case at an identity type reads of a line's parts: the
    predicate at the line of its path type, at every later stage of the
    environment of a composition's paths. *)
Definition gid_path_kan (l : nat) (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) : Prop :=
  forall b t s, gkan l (id_line delta A a0 a1) (cenv_shift s (id_env b t rho delta)) (dcomp s dvar).

Theorem gkan_id l A a0 a1 rho delta : cereg rho -> gid_path_kan l A a0 a1 rho delta -> gkan l (TId A a0 a1) rho delta.
Proof.
  intros G K; apply (gkan_of_off _ _ _ _ G).
  intros Delta A' r r' a t b T Bm H Er Sa.
  assert (Ea : decide [] (csubst delta a) = false).
  { destruct (decide _ _) eqn:E; [| reflexivity].
    exfalso; apply Sa, (proj1 (NbeStageCases.decide_csat _ _) E). }
  pose proof (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Hb & Ht & _).
  assert (Rb : creg (ceval Bm rho delta)) by apply creg_eval, G.
  assert (Mt : forall s0 x, cmono (ctube T rho delta s0 x))
    by (intros; exact (proj1 (creg_eval _ _ _ (cereg_shift _ _ G)))).
  (* the base's head: a neutral, or a pair *)
  destruct (cper_id_heads _ _ _ _ _ _ _ G Hb) as [((cb & Hw) & _) | (e & Nw & _)].
  2:{ apply (gcom_id_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Er Sa).
      intros cb X; exfalso.
      exact (cidp_cneut _ (proj1 Rb) _ _ (cidp_ext _ _ _ (comp_eq_shift_dvar _ Rb) X) Nw). }
  (* every clause of the tube reads a pair, or some clause does not *)
  destruct (list_split (fun C => exists cf, cidp (ctube T rho delta (NbeStageCases.face_stage C dvar) (face_mgu C 0)) cf)
    (fun C => ~ exists cf, cidp (ctube T rho delta (NbeStageCases.face_stage C dvar) (face_mgu C 0)) cf)
    clause_ok (stuck_clauses (csubst (dcomp dvar delta) a))) as [Hall | (C0 & HC0 & Ok0 & Q0)].
  { intros C HC Ok.
    destruct (cper_id_heads _ _ _ _ _ _ _ (cereg_shift _ _ G)
      (Ht (NbeStageCases.face_stage C dvar) (face_mgu C 0) (NbeStageCases.face_stage_sat a delta dvar C HC Ok)))
      as [(X & _) | (e & X & _)]; [left; exact X |].
    right; intros (cf & Y); exact (cidp_cneut _ (Mt _ _) _ _ Y X). }
  - (* pairs *)
    assert (St : forall s0 x, Semantics.sat (dcomp s0 delta) a -> cstab (ctube T rho delta s0 x))
      by (intros s0 x Hs; exact (cper_id_cstab _ _ _ _ _ _ _ (cereg_shift _ _ G) (Ht _ _ Hs))).
    assert (Na : ~ Semantics.sat (dcomp dvar delta) a)
      by (intros S; apply Sa, (proj1 (Semantics.sat_ext _ _ _ (dcomp_id_l delta)) S)).
    apply (gkan_id_pair l A a0 a1 rho delta Delta A' r r' a t b T Bm G H cb Hw); [| exact Er | exact Ea | intros; apply K].
    intros s x Hs.
    assert (Hs' : Semantics.sat (dcomp (dcomp s dvar) delta) a).
    { apply sat_later_iff.
      refine (proj2 (Semantics.sat_ext _ _ _ _) Hs).
      exact (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_id_l delta)). }
    destruct (tube_pair_later a T rho delta G St dvar Na Hall s x Hs') as (cf & X).
    exists cf; refine (cidp_ext _ _ _ _ X).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_shift_seq _ _ _ G (dcomp_id_r s))
      (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl _)))).
  - (* one neutral *)
    apply (gcom_id_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Er Sa).
    intros cb' X Hall'.
    destruct (Hall' C0 HC0 Ok0) as (n & Hn).
    exact (Q0 (tube_clause_ridpair_inv T rho delta dvar C0 n G Hn)).
Qed.

(** * Examples *)

(** At an identity type of booleans, given the predicate at the line of
    its path type. *)
Example gkan_id_bool l rho delta : cereg rho -> gid_path_kan l TBool ttrue ttrue rho delta ->
  gkan l (TId TBool ttrue ttrue) rho delta.
Proof. exact (gkan_id l TBool ttrue ttrue rho delta). Qed.
