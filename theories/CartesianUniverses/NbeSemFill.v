(** The filler of a composition (Syntax.v's [fill]) in C4's
    completeness model: given the premises of [T_com] as
    NbeFundMotive.v's [ccom_coh] states them, the motives at every
    substitution of dimensions, the filler is typed at the line
    ([cv_has_fill]), is the base at [r] ([cv_fill_base]) and the tube
    on the cofibration ([cv_fill_tube]). A substitution of dimensions
    in the filler's context reads its direction at the instance of the
    filler under the rest ([fill_inst]), which is a composition whose
    premises are those of [T_com] at the rest ([fill_prem]), so each
    statement is NbeSemCom.v's [csem_com], [csem_com_refl] or
    [csem_com_tube] at an instance.

    Source: Written here, following C3's NbeSemFill.v (CartesianCircle),
    unchanged but for the premise of NbeSemCom.v's rules, here
    NbeKanUGlueOff.v's [cuhyps_kan_all]
    (part (n3d8d4b4e) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFundMotive,
    CartesianUniverses.NbeSemCom, CartesianUniverses.NbeKanUGlueOff,
    CartesianUniverses.Induction, CartesianUniverses.ContextLaws,
    CartesianUniverses.DimStability, CartesianInterval.Stability,
    CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment.
From Loquat.CartesianUniverses Require Export NbeFundMotive NbeSemCom.
From Loquat.CartesianUniverses Require Import NbeKanUGlueOff Induction ContextLaws DimStability.

Section Fill.

(** The premises of [T_com], as NbeFundMotive.v's [ccom_coh] states
    them. *)
Variables (phi : list cof) (Gamma : list ty) (A : ty) (r : dim) (a : cof) (t b : tm).
Hypotheses (KA : cv_ty (cshift_ctx phi) (dshift_ctx Gamma) A)
  (Ht : cv_has (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A)
  (Hb : cv_has phi Gamma b (ty_dsubst1 r A))
  (Htb : cv_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)).

(** The premises of [T_com] at an instance, as [csem_com] reads
    them. *)
Lemma fill_prem zeta :
  ckv (cshift_ctx (map (csubst zeta) phi)) (dshift_ctx (dctx zeta Gamma)) (ty_dsubst (dup zeta) A)
    (ty_dsubst (dup zeta) A) /\
  csem_has_ty (cshift (csubst zeta a) :: cshift_ctx (map (csubst zeta) phi)) (dshift_ctx (dctx zeta Gamma))
    (tm_dsubst (dup zeta) t) (ty_dsubst (dup zeta) A) /\
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta b)
    (ty_dsubst1 (dsubst zeta r) (ty_dsubst (dup zeta) A)) /\
  csem_tm_eq (csubst zeta a :: map (csubst zeta) phi) (dctx zeta Gamma)
    (tm_dsubst1 (dsubst zeta r) (tm_dsubst (dup zeta) t)) (tm_dsubst zeta b)
    (ty_dsubst1 (dsubst zeta r) (ty_dsubst (dup zeta) A)).
Proof.
  pose proof (ckv_dc_line _ _ _ _ (proj1 KA) zeta) as K.
  pose proof (Ht (dup zeta)) as T1; pose proof (Hb zeta) as B1; pose proof (Htb zeta) as TB1; dnorm.
  split; [exact K | split; [exact T1 | split; assumption]].
Qed.

(** A substitution of dimensions in the filler's context reads its
    direction at the instance of the filler under the rest. *)
Lemma fill_inst zeta :
  let zt := fun n => zeta (S n) in
  tm_dsubst zeta (fill A r a t b) =
    com (ty_dsubst (dup zt) A) (dsubst zt r) (zeta 0) (csubst zt a) (tm_dsubst (dup zt) t) (tm_dsubst zt b) /\
  ty_dsubst zeta A = ty_dsubst1 (zeta 0) (ty_dsubst (dup zt) A) /\
  tm_dsubst zeta t = tm_dsubst1 (zeta 0) (tm_dsubst (dup zt) t) /\
  map (csubst zeta) (cshift_ctx phi) = map (csubst zt) phi /\
  dctx zeta (dshift_ctx Gamma) = dctx zt Gamma.
Proof.
  intros zt.
  assert (Q : seq zeta (dcomp (dscons (zeta 0) dvar) (dup zt)))
    by (intros [| n]; [reflexivity |]; unfold dcomp, dup, zt; cbn; destruct (zeta (S n)); reflexivity).
  split; [| split; [| split; [| split]]].
  - rewrite (tm_dsubst_ext _ _ _ Q); unfold dcomp; rewrite <- tm_dsubst_comp, tm_dsubst_fill.
    exact (fill_dsubst1 _ _ _ _ _ _).
  - rewrite (ty_dsubst_ext _ _ _ Q); unfold dcomp; rewrite <- ty_dsubst_comp; reflexivity.
  - rewrite (tm_dsubst_ext _ _ _ Q); unfold dcomp; rewrite <- tm_dsubst_comp; reflexivity.
  - unfold cshift_ctx; rewrite map_map; apply map_ext; intros c; unfold cshift; rewrite csubst_comp.
    apply csubst_ext; intros n; reflexivity.
  - rewrite <- dctx_dshift, dctx_comp; apply map_ext; intros T; apply ty_dsubst_ext; intros n; reflexivity.
Qed.

(** * The filler *)

(** The filler is typed at the line. *)
Lemma cv_has_fill : cv_has (cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) A.
Proof.
  intros zeta; destruct (fill_inst zeta) as (Ef & EA & _ & Ep & EG); rewrite Ef, EA, Ep, EG.
  destruct (fill_prem (fun n => zeta (S n))) as (K & T1 & B1 & TB1); exact (csem_com _ _ _ _ _ _ _ _ cuhyps_kan_all K T1 B1 TB1).
Qed.

(** At [r] the filler is the base. *)
Lemma cv_fill_base : cv_eq phi Gamma (tm_dsubst1 r (fill A r a t b)) b (ty_dsubst1 r A).
Proof.
  rewrite fill_dsubst1; intros zeta; dnorm; destruct (fill_prem zeta) as (K & T1 & B1 & TB1).
  refine (csem_com_refl _ _ _ _ _ _ _ _ cuhyps_kan_all K T1 B1 TB1 _); apply Entailment.E_refl.
Qed.

(** On the cofibration the filler is the tube. *)
Lemma cv_fill_tube : cv_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) t A.
Proof.
  intros zeta; destruct (fill_inst zeta) as (Ef & EA & Et & Ep & EG); cbn [map]; rewrite Ef, Et, EA, Ep, EG.
  replace (csubst zeta (cshift a)) with (csubst (fun n => zeta (S n)) a)
    by (unfold cshift; rewrite csubst_comp; apply csubst_ext; intros n; reflexivity).
  destruct (fill_prem (fun n => zeta (S n))) as (K & T1 & B1 & TB1); apply csem_com_tube.
  - exact cuhyps_kan_all.
  - exact (ckv_le _ _ _ _ _ (Stability.cof_le_tl _ _) K).
  - exact (csem_tm_le _ _ _ _ _ _ (Stability.cof_le_mid _ _ _) T1).
  - exact (csem_tm_le _ _ _ _ _ _ (Stability.cof_le_tl _ _) B1).
  - exact (csem_tm_le _ _ _ _ _ _ (Stability.cof_le_mid _ _ _) TB1).
  - apply Entailment.E_hyp, in_eq.
Qed.

End Fill.
