(** The path of a composition at an identity type in C5's gluing family,
    glued at the line's path type, for part (n5d5c6c3) of C5's Norm
    (docs/plans/c5-norm.md). Off the cofibration, where the base of a
    composition at [TId A a0 a1] and its tube at every consistent clause
    of the cofibration read pairs, the composition is the pair of the
    joined cofibration and the composition at the path type, of the
    system [tsys] of the tube's paths and of the base's path
    (GluingIdPrem.v's [gid_pair], by GluingComIdClauses.v's
    [com_id_pair_clauses]). The Kan predicate at the path type, at every
    later stage of the paths' environment ([id_env]), glues that
    composition at the path type to the composition at [id_line]
    ([gcom_gl], at GluingIdPrem.v's [gid_path_prem]); both it and the
    path of the composition at the identity type are tied to the one
    term (GluingReflectId.v's [gtie_idpath]), so the two computations
    are related in the completeness model ([gtie_cper]), and the path is
    glued at the line's path type ([gid_out]), as NbeIdOutPart.v's
    [cper_id_out_path] relates it in the completeness model; it is
    constant under the joined cofibration (GluingComIdEq.v's
    [com_id_const]).

    Source: Written here, following C5's GluingSumOut.v ([gsum_out], the
    payload of a composition at a sum glued at the part), with a pair's
    path in place of an injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Export GluingIdPrem.
From Loquat.CartesianTarget Require Import GluingKanTieValid GluingContrTy GluingReflectId NbeComId NbeIdPrem
  GluingClauseSys Presupposition NbeSemIdJRead.
Import ListNotations.

Section Out.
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

Local Notation q' := (dsubst delta r').
Local Notation D' := (dscons q' delta).
Local Notation cc := (ceval (com (TId A a0 a1) r r' a T Bm) rho delta).

(** * The path glued at the line's path type *)

(** The path type at the paths' environment, at the composition's
    target, equals the line's path type at the target. *)
Lemma gid_out_path : cteq l Xp Ep (dscons q' dvar) Y rho D'.
Proof.
  pose proof (gie_to_path l A a0 a1 rho delta Delta A' r r' a t b T Bm G H dvar q') as C.
  assert (G0 : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
  assert (G1 : cereg (cenv_shift dvar Ep)) by (apply cereg_shift, GE).
  apply (cteq_sym _ _ _ _ _ _ _ G0 G1) in C.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G0 GE G (ceenv_shift_dvar _ GE) _ (ceenv_shift_dvar _ G) _ C).
  - intros [| i]; [reflexivity | exact (dcomp_id_l dvar i)].
  - intros [| i]; [reflexivity | exact (dcomp_id_l delta i)].
Qed.

(** Off the cofibration, given the Kan predicate at the path type at
    every later stage of the paths' environment, the composition at the
    identity type is the pair of the joined cofibration and the
    composition at the path type, which is glued at the line's path type
    to the path of the composition's value, and tied to it. *)
Theorem gid_out : (forall s, gkan l Xp (cenv_shift s Ep) (dcomp s dvar)) ->
  let v := com X q q' (csubst delta a) (tsys p Cs) b0 in
  tm_eq [] Delta (com A' q q' (csubst delta a) t b)
    (com_id L e0 e1 q q' (csubst delta a) (tcof c Cs) (tsys p Cs) cb b0) (ty_dsubst1 q' (TId L e0 e1)) /\
  gl l Y rho D' Delta (ty_dsubst1 q' X) v (cidpath cc) /\
  gtie Delta (ty_dsubst1 q' X) v (cidpath cc) /\
  tm_eq [cor (cand (csubst delta a) (csubst1 q' (tcof c Cs))) (cand (ceq q q') cb)] Delta v
    (tm_dsubst1 q' (plam (tm_dshift e0))) (ty_dsubst1 q' X).
Proof.
  intros K v.
  pose proof (gid_path_prem l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 PA PP EA EP DP QL Hs c p Hcp
    cb cb' b0 Hb Eb Eb0 Gb Ea Hf) as Pp.
  destruct (proj2 (gid_pair l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL c p Hcp cb b0 Eb Eb0 Gb Ea))
    as (Eq & Cv).
  (* The composition at the path type, glued and tied to its value. *)
  pose proof (gcom_gl _ _ _ _ _ _ _ _ _ _ _ _ _ GE K Pp) as Gp.
  pose proof (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ GE Pp) as Tp.
  rewrite !dsubst_id, csubst_id in Gp, Tp.
  (* The composition at the identity type is the pair, so its path is tied to it. *)
  pose proof (ty_eq_dsubst1 [] Delta _ _ q' QL) as Q.
  pose proof (kan_ok_com_eq _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL) as Ec.
  pose proof (E_trans _ _ _ _ _ _ (E_conv _ _ _ _ _ _ Ec Q) Eq) as Ev.
  pose proof (gtie_conv _ _ _ _ _ _ Q (E_conv _ _ _ _ _ _ Ev (TE_sym _ _ _ _ Q))
    (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G H)) as Tc.
  pose proof (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ev) Ev) as Ev2.
  change (ty_dsubst1 q' (TId L e0 e1)) with (TId (ty_dsubst1 q' L) (tm_dsubst1 q' e0) (tm_dsubst1 q' e1)) in Tc, Ev2.
  unfold com_id in Ev2.
  pose proof (gtie_idpath _ _ _ _ _ _ _ _ _ (TE_refl _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ Q))) Ev2 (creg_eval _ _ _ G) Tc)
    as Tv.
  change (gtie Delta (TPath (ty_dshift (ty_dsubst1 q' L)) (tm_dsubst1 q' e0) (tm_dsubst1 q' e1)) v (cidpath cc)) in Tv.
  assert (EX : ty_dsubst1 q' X = TPath (ty_dshift (ty_dsubst1 q' L)) (tm_dsubst1 q' e0) (tm_dsubst1 q' e1))
    by exact (ty_dsubst_tpath_shift _ _ _ _).
  rewrite <- EX in Tv.
  (* Two values tied to one term are related, so the path is glued. *)
  pose proof (gty_rel_end _ _ _ _ _ q' GE (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Pp)) as Rel.
  pose proof (gl_typed _ _ _ _ _ _ _ _ Gb) as Hb0.
  pose proof (gtie_cper _ _ _ _ _ _ _ _ GE (has_ty_wf_ctx _ _ _ _ Hb0) (creg_eval _ _ _ GE)
    (creg_idpath _ (creg_eval _ _ _ G)) Rel Tp Tv) as Pc.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE G gid_out_path)) in Pc.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GE G gid_out_path Pc Gp) as Gv.
  rewrite Nat.max_id in Gv.
  split; [exact Ev | split; [exact Gv | split; [exact Tv | exact Cv]]].
Qed.

End Out.
