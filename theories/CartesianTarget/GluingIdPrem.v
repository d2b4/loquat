(** The premises of a composition at the path type of an identity type
    in C5's gluing family, for part (n5d5c6c3) of C5's Norm
    (docs/plans/c5-norm.md). Off its cofibration, where the base of a
    composition at [TId A a0 a1] and its tube at every consistent clause
    of the cofibration read pairs, NbeIdPrem.v composes at the path type
    [id_line] under the paths of the base and of the tube ([id_env]).
    In the gluing, that composition, of the system [tsys] of the tube's
    paths and of the base's path, has the premises of the Kan predicate
    ([gid_path_prem]): the line's path type is related to [id_line] at
    the composition's own stage ([gid_rel]), the composition is well
    typed ([gid_pair], by GluingComIdClauses.v's [com_id_pair_clauses]),
    the tube and the base are glued and tied there (GluingIdEnv.v's
    [gie_tube] and [gie_base]), and the model's premises are NbeIdPrem.v's
    [ckan_prem_id_path].

    Source: Written here, following C5's GluingSumPrem.v
    ([gsum_part_prem], the premises of the composition at a part of a
    sum), with a pair's path in place of an injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingIdEnv.
From Loquat.CartesianTarget Require Import NbeComId NbeIdPrem GluingComIdClauses GluingClauseSys NbeSumPrem GluingSumPart Presupposition NbeSemComplete.
Import ListNotations.

Section Prem.
Variables (l : nat) (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TId A a0 a1) rho delta Delta A' r r' a t b T Bm).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Variables (L : ty) (e0 e1 : tm) (PA PP : (nat -> nat) -> stage -> gtype) (EA EP : (nat -> nat) -> stage -> gterm).
Hypotheses (DP : forall xi s, glu l (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PP xi s) (EP xi s))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TId L e0 e1))
  (Hs : gid_parts A a0 a1 Eg Dg PA EA PP (dshift_ctx Delta) L e0 e1).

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

(** * The line *)

(** The line's path type is related to the path type at the composition's
    own stage. *)
Lemma gid_rel : gty_rel (dshift_ctx Delta) X Xp (cenv_shift dshift Ep) (dup dvar).
Proof.
  assert (GEg : cereg Eg) by (apply cereg_shift, G).
  pose proof (gty_rel_conv _ _ _ _ _ _ GEg QL (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hr.
  intros tau xi Delta' Hxi HD.
  destruct (Hr tau xi Delta' Hxi HD) as (k & C); cbn [ty_dsubst ty_ren] in C.
  pose proof (cereg_cenv_ctx Delta' (fun k => k)) as Gz.
  assert (GEt : cereg (cenv_ren xi (cenv_shift tau Eg))) by (apply cereg_ren, cereg_shift, GEg).
  apply (cteq_id_path _ _ _ _ _ _ _ _ _ _ _ Gz GEt) in C.
  exists k; rewrite id_line_part.
  cbn [ty_dsubst ty_ren]; rewrite ty_dsubst_up_shift, ty_ren_dshift.
  assert (GR : cereg (cenv_ren xi (cenv_shift tau (cenv_shift dshift Ep)))) by (apply cereg_ren, cereg_shift, cereg_shift, GE).
  apply (cteq_part_r _ _ _ _ _ _ (cenv_ren xi (cenv_shift tau Eg)) _ _ Gz GR GEt (ceenv_refl _)).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gz GEt Gz GEt (ceenv_refl _) (seq_refl _) (ceenv_refl _) _ C).
  intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  destruct (delta i); reflexivity.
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
  (Eb0 : tm_eq [cb] Delta b0 (tm_dsubst1 q (plam (tm_dshift e0))) (ty_dsubst1 q X))
  (Gb : gl l Y (Es dvar) (Dp dvar q) Delta (ty_dsubst1 q X) b0 (cidpath (ceval Bm rho delta))).
Hypotheses (Ea : decide [] (csubst delta a) = false)
  (Hf : forall s x, Semantics.sat (dcomp s delta) a -> exists cf, cidp (ctube T rho delta s x) cf).

(** * The premises *)

(** Off the cofibration, the composition at the path type, of the system
    of the tube's paths and of the base's path, is well typed, and the
    composition at the identity type is the pair of the joined
    cofibration and that composition, which is constant under the
    joined cofibration. *)
Lemma gid_pair : kan_ok [] Delta X q (dsubst delta r') (csubst delta a) (tsys p Cs) b0 /\
  tm_eq [] Delta (com (TId L e0 e1) q (dsubst delta r') (csubst delta a) t b)
    (com_id L e0 e1 q (dsubst delta r') (csubst delta a) (tcof c Cs) (tsys p Cs) cb b0)
    (ty_dsubst1 (dsubst delta r') (TId L e0 e1)) /\
  tm_eq [cor (cand (csubst delta a) (csubst1 (dsubst delta r') (tcof c Cs))) (cand (ceq q (dsubst delta r')) cb)] Delta
    (com X q (dsubst delta r') (csubst delta a) (tsys p Cs) b0) (tm_dsubst1 (dsubst delta r') (plam (tm_dshift e0)))
    (ty_dsubst1 (dsubst delta r') X).
Proof.
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL) as HK.
  assert (Hent : entails [cshift (csubst delta a)] (dnf Cs)).
  { apply (proj1 (nf_equiv _ _)); exact (entails_shift [csubst delta a] _ (proj1 (ccanon_entails _ Ea))). }
  pose (Hcl := fun C HC Hok => let K := Hcp C HC Hok in
    Logic.conj (proj1 (proj2 K)) (Logic.conj (proj1 (proj2 (proj2 K))) (proj1 (proj2 (proj2 (proj2 K)))))).
  pose (Hov := fun C C' HC HC' Hok Hok' Hj =>
    gio_overlap l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL c p Hcp C C' HC HC' Hok Hok' Hj).
  exact (com_id_pair_clauses Delta L e0 e1 q (dsubst delta r') (csubst delta a) t b c p Cs cb b0 HK Hent Hcl Hov
    (gis_source l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL c p Hcp cb b0 Eb Gb)
    (gl_typed _ _ _ _ _ _ _ _ Gb) Eb0 Eb).
Qed.

(** Off the cofibration, where the base and the tube at every stage that
    satisfies the cofibration read pairs, the composition at the path
    type, of the system of the tube's paths and of the base's path, under
    the paths of the base and of the tube, has the premises of the Kan
    predicate. *)
Theorem gid_path_prem : gcom_prem l Xp Ep dvar Delta X q (dsubst delta r') (csubst delta a)
  (tsys p Cs) b0 (papp (var 1) (dvar 0)) (var 0).
Proof.
  pose proof (ckan_prem_id_path l A A a0 a1 a0 a1 rho rho delta r r r' r' a a T T Bm Bm cb' G G
    (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) Hb Hf) as M.
  destruct (gie_base l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL cb cb' b0 Hb Eb Gb) as (Gb' & Yb).
  apply gcom_prem_of.
  - exact gid_rel.
  - intros s x; exact (gty_one_model _ _ _ _ _ _ _ _ _ (GS s) (cereg_shift _ _ GE)
      (gie_to_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H s x)
      (gip_line l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 PA PP EA EP DP Hs s x)).
  - rewrite !dsubst_id, csubst_id; exact (proj1 gid_pair).
  - intros s x Hs'; apply (proj1 (sp_sat delta s a)) in Hs'.
    apply gl_one_of_gl; [apply cereg_shift, GE | apply creg_eval, cereg_shift, GE |].
    exact (proj1 (gie_tube l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL c p Hcp Ea s x Hs')).
  - intros s x Hs'; apply (proj1 (sp_sat delta s a)) in Hs'.
    exact (proj2 (gie_tube l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL c p Hcp Ea s x Hs')).
  - rewrite dsubst_id; exact Gb'.
  - rewrite dsubst_id; exact Yb.
  - exact M.
Qed.

End Prem.
