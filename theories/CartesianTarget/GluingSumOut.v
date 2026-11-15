(** The payload of a composition at a sum in C5's gluing family, glued at
    the part. Off the cofibration, where the base of a composition at
    [TSum A B] and its tube on the cofibration read injections into the
    part [bp], the composition equals the injection of the composition
    at the part, of the projection of the tube and of the base's payload
    (GluingSumPrem.v's [gsp_kan], by GluingComSumEq.v's [com_sum_inj]).
    The Kan predicate at the part, at every later stage of the payloads'
    environment ([part_env]), glues that composition at every stage to
    the composition at the part ([gcom_gl], at GluingSumPrem.v's
    [gsum_part_prem]); both it and the payload of the composition at the
    sum are tied to the one term, so the two computations are related in
    the completeness model ([gtie_cper]), and the payload is glued at the
    part ([gsum_out]), as NbeSumOutPart.v's [cper_sum_out_part] relates it
    in the completeness model. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumOutPart.v (the payload in
    the completeness model) and GluingKanSigma.v (the first projection of
    a composition at Σ, glued by the Kan predicate at the first
    components' line).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Export GluingSumPrem.
From Loquat.CartesianTarget Require Import GluingKanTieValid GluingContrTy GluingReflectSum NbeRbSum NbeSumPrem
  GluingComSumEq Presupposition.
Import ListNotations.

(** * The payload glued at the part *)

Section Out.
Variables (l : nat) (A B : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TSum A B) rho delta Delta A' r r' a t b T Bm).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Variables (bp : bool) (L1 L2 : ty) (PA PB : (nat -> nat) -> stage -> gtype) (EA EB : (nat -> nat) -> stage -> gterm).
Hypotheses (DA : forall xi s, glu l A (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (DB : forall xi s, glu l B (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PB xi s) (EB xi s))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TSum L1 L2))
  (Hs : gsum_parts A B Eg Dg PA PB (dshift_ctx Delta) L1 L2)
  (Hw : cpart bp (ceval Bm rho delta))
  (Hf : forall s x, Semantics.sat (dcomp s delta) a -> cpart bp (ctube T rho delta s x)).

Local Notation Y := (spart bp A B).
Local Notation X := (spart bp L1 L2).
Local Notation Ep := (part_env Bm T rho delta).
Local Notation Xp := (part_ty delta Y).
Local Notation q := (dsubst delta r).
Local Notation q' := (dsubst delta r').
Local Notation D' := (dscons q' delta).
Local Notation c := (ceval (com (TSum A B) r r' a T Bm) rho delta).

Let GE : cereg Ep := cereg_part_env Bm T rho delta G.

(** The part at the payloads' environment, at the composition's target,
    equals the part of the sum at the target. *)
Lemma gso_part : cteq l Xp Ep (dscons q' dvar) Y rho D'.
Proof.
  pose proof (gsp_to_part l A B rho delta Delta A' r r' a t b T Bm G H bp dvar q') as C.
  assert (G0 : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
  assert (G1 : cereg (cenv_shift dvar Ep)) by (apply cereg_shift, GE).
  apply (cteq_sym _ _ _ _ _ _ _ G0 G1) in C.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G0 GE G (ceenv_shift_dvar _ GE) _ (ceenv_shift_dvar _ G) _ C).
  - intros [| i]; [reflexivity | exact (dcomp_id_l dvar i)].
  - intros [| i]; [reflexivity | exact (dcomp_id_l delta i)].
Qed.

(** Off the cofibration, given the Kan predicate at the part at every
    later stage of the payloads' environment, the composition at the sum
    is the injection of the composition at the part, which is glued at
    the part to the payload of the composition at the sum, and tied to
    it. *)
Theorem gsum_out : decide [] (csubst delta a) = false ->
  (forall s, gkan l Xp (cenv_shift s Ep) (dcomp s dvar)) ->
  exists b0, let v := com X q q' (csubst delta a) (tproj bp X (fill X q cbot abort b0) t) b0 in
  tm_eq [] Delta (com A' q q' (csubst delta a) t b) (sinj bp v) (ty_dsubst1 q' (TSum L1 L2)) /\
  gl l Y rho D' Delta (ty_dsubst1 q' X) v (cout c) /\
  gtie Delta (ty_dsubst1 q' X) v (cout c).
Proof.
  intros Ea K.
  destruct (gsum_part_prem l A B rho delta Delta A' r r' a t b T Bm G H bp L1 L2 PA PB EA EB DA DB QL Hs Hw Hf Ea)
    as (b0 & Eb & Pp).
  pose proof (gl_typed _ _ _ _ _ _ _ _ (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ Pp)) as Hb0.
  rewrite dsubst_id in Hb0.
  destruct (gsp_kan l A B rho delta Delta A' r r' a t b T Bm G H bp L1 L2 PA PB EA EB DA DB QL Hs Hw Hf b0 Ea Hb0 Eb)
    as (_ & Eq).
  exists b0; intros v.
  (* The composition at the part, glued and tied to its value. *)
  pose proof (gcom_gl _ _ _ _ _ _ _ _ _ _ _ _ _ GE K Pp) as Gp.
  pose proof (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ GE Pp) as Tp.
  rewrite !dsubst_id, csubst_id in Gp, Tp.
  (* The composition at the sum is its injection, so the payload is tied to it. *)
  pose proof (ty_eq_dsubst1 [] Delta _ _ q' QL) as Q.
  pose proof (kan_ok_com_eq _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL) as Ec.
  pose proof (E_trans _ _ _ _ _ _ (E_conv _ _ _ _ _ _ Ec Q) Eq) as Ev.
  pose proof (gtie_conv _ _ _ _ _ _ Q (E_conv _ _ _ _ _ _ Ev (TE_sym _ _ _ _ Q))
    (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G H)) as Tc.
  cbn [ty_dsubst1 ty_dsubst] in Tc, Ev.
  pose proof (gtie_out bp _ _ _ _ _ _ c (TE_refl _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ Q)))
    (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ev) Ev) (creg_eval _ _ _ G) Tc) as Tv.
  rewrite <- spart_dsubst in Tv.
  (* Two values tied to one term are related, so the payload is glued. *)
  pose proof (gty_rel_end _ _ _ _ _ q' GE (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Pp)) as Rel.
  pose proof (gtie_cper _ _ _ _ _ _ _ _ GE (has_ty_wf_ctx _ _ _ _ Hb0) (creg_eval _ _ _ GE)
    (creg_out _ (creg_eval _ _ _ G)) Rel Tp Tv) as Pc.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE G gso_part)) in Pc.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GE G gso_part Pc Gp) as Gv.
  rewrite Nat.max_id in Gv.
  split; [exact Ev | split; [exact Gv | exact Tv]].
Qed.

End Out.
