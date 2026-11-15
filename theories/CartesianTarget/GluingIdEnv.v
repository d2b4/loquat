(** The paths of a composition at an identity type in C5's gluing family,
    at the environment of the composition at the path type, for part
    (n5d5c6c3) of C5's Norm (docs/plans/c5-norm.md). Off the
    cofibration, where the base and the tube at every consistent clause
    of the cofibration read pairs, NbeIdPrem.v composes at the path type
    [id_line] under the paths of the base and of the tube ([id_env]).
    The line's path type at a point is related to [id_line] at the
    composition's own stage ([gie_to_path]); the base's path is glued
    there to the base of the composition at the path type, and tied to
    it ([gie_base]); and at a stage that satisfies the cofibration, the
    system of the tube's paths ([tsys]) equals the path of the pair at a
    clause the stage hits ([gie_tsys]), so it is glued there to the
    tube of the composition at the path type, and tied to it
    ([gie_tube]), as GluingIdOverlap.v's [gio_gl] glues that path.

    Source: Written here, following C5's GluingSumPart.v ([gsp_to_part],
    [gsp_tube] and [gsp_base], payloads of injections at the
    environment of the composition at a part), with a pair's path in
    place of an injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Export GluingIdSource.
From Loquat.CartesianTarget Require Import NbeComId NbeIdPart NbeSumPart GluingSumPart NbeStageCases GluingClauseSys
  GluingComIdClauses GluingIdJoin Presupposition.
Import ListNotations.

Section Env.
Variables (l : nat) (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TId A a0 a1) rho delta Delta A' r r' a t b T Bm).
Variables (L : ty) (e0 e1 : tm).
Hypothesis (QL : ty_eq [] (dshift_ctx Delta) A' (TId L e0 e1)).

Local Notation Y := (TPath (ty_dshift A) a0 a1).
Local Notation X := (TPath (ty_dshift L) e0 e1).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).
Local Notation W th := (dctx th (dshift_ctx Delta)).
Local Notation Cs := (stuck_clauses (csubst delta a)).
Local Notation sC C := (NbeStageCases.face_stage C dvar).
Local Notation tc C := (ctube T rho delta (sC C) (face_mgu C 0)).
Local Notation q := (dsubst delta r).
Local Notation Ep := (id_env Bm T rho delta).
Local Notation Xp := (id_line delta A a0 a1).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let GE : cereg Ep := cereg_id_env Bm T rho delta G.

(** The line's path type at a point is related to the path type at the
    composition's own stage. *)
Lemma gie_to_path s x : cteq l Y (Es s) (Dp s x) Xp (cenv_shift s Ep) (dscons x (dcomp s dvar)).
Proof.
  rewrite id_line_part.
  apply (cteq_part_r _ _ _ _ _ _ (Es s) _ _ (GS s) (cereg_shift _ _ GE) (GS s) (ceenv_refl _)).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (GS s) (GS s) (ceenv_refl _) (seq_refl _) (ceenv_refl _)
    (seq_sym _ _ (seq_part delta s x)) _).
  exact (cteq_id_path _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H s x)).
Qed.

Variables (c : list Normal.eqn -> cof) (p : list Normal.eqn -> tm).
Hypothesis Hcp : forall C, In C Cs -> clause_ok C = true ->
  (exists cf', cidp (tc C) cf' /\ entails [c C] cf' /\ entails [cf'] (c C)) /\
  has_ty [] (W (face_mgu C)) (p C) (ty_dsubst (face_mgu C) X) /\
  tm_eq [] (W (face_mgu C)) (tm_dsubst (face_mgu C) t) (idpair (c C) (p C)) (ty_dsubst (face_mgu C) (TId L e0 e1)) /\
  tm_eq [c C] (W (face_mgu C)) (p C) (tm_dsubst (face_mgu C) (plam (tm_dshift e0))) (ty_dsubst (face_mgu C) X) /\
  gl l Y (Es (sC C)) (Dp (sC C) (face_mgu C 0)) (W (face_mgu C)) (ty_dsubst (face_mgu C) X) (p C) (cidpath (tc C)).

Variables (cb cb' : cof) (b0 : tm).
Hypotheses (Hb : cidp (ceval Bm rho delta) cb')
  (Eb : tm_eq [] Delta b (idpair cb b0) (ty_dsubst1 q (TId L e0 e1)))
  (Gb : gl l Y (Es dvar) (Dp dvar q) Delta (ty_dsubst1 q X) b0 (cidpath (ceval Bm rho delta))).

(** * The base *)

(** The base's path, glued to the base of the composition at the path
    type, and tied to it. *)
Lemma gie_base : gl l Xp Ep (dscons q dvar) Delta (ty_dsubst1 q X) b0 (ceval (var 0) Ep dvar) /\
  gtie Delta (ty_dsubst1 q X) b0 (ceval (var 0) Ep dvar).
Proof.
  assert (G0 : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & MB & _).
  destruct (cper_id_path _ _ _ _ _ _ _ _ G MB Hb) as (_ & Pc).
  pose proof (cper_eenv _ _ _ _ _ _ _ G G0 (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (seq_dvar_cons _ delta)) Pc)
    as P1.
  apply (proj2 (id_cper_iff _ _ _ _ _ _ _ _ _ _ _ (creg_id_b Bm rho delta G) (creg_id_t T rho delta G) G)) in P1.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (seq_dvar_cons _ _)) in P1.
  pose proof (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 Ep dvar GE)) P1) as P2.
  assert (C : cteq l Y (Es dvar) (Dp dvar q) Xp Ep (dscons q dvar)).
  { exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 (cereg_shift _ _ GE) G0 GE (ceenv_refl _) (seq_refl _)
      (ceenv_shift_dvar _ GE) (seq_dvar_cons _ _) (gie_to_path dvar q)). }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G0 GE C P2 Gb) as M.
  rewrite Nat.max_id in M; split; [exact M |].
  exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 Ep dvar GE))
    (gis_btie l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL cb b0 Eb)).
Qed.

(** * The tube *)

Hypothesis Ea : decide [] (csubst delta a) = false.

(** At a stage that satisfies the cofibration, the system of the tube's
    paths is the path of the pair at a clause the stage hits. *)
Lemma gie_tsys s x : Semantics.sat (dcomp s delta) a -> exists C,
  In C Cs /\ clause_ok C = true /\ (forall n, dsubst (dscons x s) (face_mgu C n) = dscons x s n) /\
  tm_eq [] (dctx s Delta) (tm_dsubst (dscons x s) (tsys p Cs)) (tm_dsubst (dscons x s) (p C)) (ty_dsubst (dscons x s) X).
Proof.
  intros Ha.
  assert (Hs : Semantics.sat s (csubst delta a)) by exact (proj2 (Semantics.sat_csubst s delta a) Ha).
  destruct (clauses_hit (csubst delta a) s x Ea Hs) as (C & HC & Hok & Sc).
  assert (Fac : forall n, dsubst (dscons x s) (face_mgu C n) = dscons x s n)
    by (intros n; exact (face_mgu_factor C _ (dvar n) Hok Sc)).
  exists C; split; [exact HC |]; split; [exact Hok |]; split; [exact Fac |].
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL) as HK.
  pose (Hcl := fun C HC Hok => let K := Hcp C HC Hok in
    Logic.conj (proj1 (proj2 K)) (Logic.conj (proj1 (proj2 (proj2 K))) (proj1 (proj2 (proj2 (proj2 K)))))).
  pose (Hov := fun C C' HC HC' Hok Hok' Hj =>
    gio_overlap l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL c p Hcp C C' HC HC' Hok Hok' Hj).
  assert (Hent : entails [cshift (csubst delta a)] (dnf Cs)).
  { apply (proj1 (nf_equiv _ _)); exact (entails_shift [csubst delta a] _ (proj1 (ccanon_entails _ Ea))). }
  assert (HW : wf_ty [cshift (csubst delta a)] (dshift_ctx Delta) X).
  { refine (wf_id_path [] _ L e0 e1 (proj1 HK) _ _); apply cof_le_incl; intros z []. }
  destruct (tsys_typed _ _ X p HW Cs
    (fun C HC Hok => cl_path Delta L e0 e1 q (dsubst delta r') (csubst delta a) t b c p Cs HK Hcl C HC Hok)
    (fun C C' HC HC' Hok Hok' =>
      proj1 (cl_ov Delta L e0 e1 q (dsubst delta r') (csubst delta a) t b c p Cs HK Hcl Hov C C' HC HC' Hok Hok'))
    _ (cof_le_incl _ _ (incl_refl _)) Hent) as (_ & Et).
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ (Et C HC Hok) (dscons x s)) as E2.
  change (map (ty_dsubst (dscons x s)) (dshift_ctx Delta)) with (dctx (dscons x s) (dshift_ctx Delta)) in E2.
  rewrite dctx_dscons_dshift in E2.
  refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E2 [] (csat_le _ _ _)).
  intros z [<- | [<- | []]]; [exact (proj2 (sat_conj_iff _ _) Sc) |].
  apply (proj2 (Semantics.sat_csubst _ _ _)); exact Hs.
Qed.

(** The system of the tube's paths, at a stage that satisfies the
    cofibration, glued to the tube of the composition at the path type,
    and tied to it. *)
Lemma gie_tube s x : Semantics.sat (dcomp s delta) a ->
  gl l Xp (cenv_shift s Ep) (dscons x (dcomp s dvar)) (dctx s Delta) (ty_dsubst (dscons x s) X)
    (tm_dsubst (dscons x s) (tsys p Cs)) (ctube (papp (var 1) (dvar 0)) Ep dvar s x) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) X) (tm_dsubst (dscons x s) (tsys p Cs))
    (ctube (papp (var 1) (dvar 0)) Ep dvar s x).
Proof.
  intros Ha.
  destruct (gie_tsys s x Ha) as (C & HC & Hok & Fac & Et).
  assert (GSE : cereg (cenv_shift s Ep)) by apply cereg_shift, GE.
  pose proof (gio_gl l A a0 a1 rho delta Delta a t T G L e0 e1 c p Hcp C (dscons x s) s x Fac (fun _ => eq_refl) eq_refl
    HC Hok) as Hg.
  pose proof (gio_gtie l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL c p Hcp C (dscons x s) s x Fac
    (fun _ => eq_refl) eq_refl HC Hok) as Hy.
  destruct (gio_cof l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 c p Hcp C (dscons x s) s x Fac
    (fun _ => eq_refl) eq_refl HC Hok) as (cf & HA & _).
  rewrite dctx_dscons_dshift in Hg, Hy.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & _ & PT & _).
  destruct (cper_id_path _ _ _ _ _ _ _ _ (GS s) (PT s x Ha) HA) as (_ & Pc).
  apply (proj2 (id_cper_iff _ _ _ _ _ _ _ _ _ _ _ (creg_id_b Bm rho delta G) (creg_id_t T rho delta G) G)) in Pc.
  pose proof (cper_r_ccof _ _ _ _ _ _ GSE (creg_eval _ _ _ GSE) (id_tube_cof Bm T rho delta s x G) Pc) as Pc2.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) GSE (gie_to_path s x) Pc2 Hg) as M.
  rewrite Nat.max_id in M.
  pose proof (has_ty_wf_ty _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Hg)) as HX.
  split.
  - exact (gl_conv _ _ _ _ _ _ _ _ _ _ GSE M (TE_refl _ _ _ HX) (E_sym _ _ _ _ _ Et)).
  - refine (gtie_conv _ _ _ _ _ _ (TE_refl _ _ _ HX) (E_sym _ _ _ _ _ Et) _).
    exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ GSE) (id_tube_cof Bm T rho delta s x G) Hy).
Qed.

End Env.
