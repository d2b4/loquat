(** Computability of the introductions of Σ and path types of C2 for
    open terms, from their parts: a pair of computable terms, the
    second at the family's instance at the first, is computable in a
    computable Σ type; and an abstraction of a dimension whose body is
    computable, with its line, at every stage and every dimension term
    is computable, in a path type that is then computable. Used by the
    fibers of equivalences (OpenFiber.v).

    Source: Written here, following C1c's OpenIntro.v
    (CartesianPiSigma), whose statements this restates for C2's
    judgments, with the typing of each side given by its rule rather
    than by presupposition, which C2 does not have yet, and the path
    type asked well formed for the same reason; after Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, §3, Case Si-C (p. 7)
    and Case Pa-C (p. 8).

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.OpenConversion,
    CartesianGlue.Injectivity, CartesianGlue.Functionality, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export OpenConversion.
From Loquat.CartesianGlue Require Import Injectivity Functionality.
Import ListNotations.

(** * Pairs *)

Theorem ocomp_pair Delta A B u v :
  ocompty Delta (TSigma A B) -> ocomp Delta A u -> ocomp Delta (ty_subst1 u B) v ->
  ocomp Delta (TSigma A B) (pair u v).
Proof.
  intros HT Hu Hv.
  destruct (ocompty_wf _ _ HT) as [HG Hw]; apply wf_sigma_inv in Hw as [HA HB].
  apply ocomp_sigma; split;
    [exact (T_pair _ _ _ _ _ _ HA HB (ocomp_typed _ _ _ Hu) (ocomp_typed _ _ _ Hv)) |].
  intros rho; pose proof (wf_ctx_dsubst rho _ HG) as HD.
  pose proof (ocompty_dsubst rho _ _ HT) as HT'; cbn [ty_dsubst] in HT'.
  pose proof (proj2 (ocompty_wf _ _ HT')) as Hw; apply wf_sigma_inv in Hw as [HA' HB'].
  apply ocompty_sigma in HT' as (_ & _ & Hf).
  pose proof (ocompfam_stage _ _ _ dvar Hf) as Hst; rewrite dctx_id, !ty_dsubst_id in Hst.
  destruct (Hst HD) as (HTA & HTB & _).
  pose proof (ocomp_dsubst rho _ _ _ Hu) as Hu'.
  pose proof (ocomp_dsubst rho _ _ _ Hv) as Hv'; rewrite ty_dsubst_subst1 in Hv'.
  pose proof (ocomp_typed _ _ _ Hu') as Hu1; pose proof (ocomp_typed _ _ _ Hv') as Hv1.
  pose proof (T_pair _ _ _ _ _ _ HA' HB' Hu1 Hv1) as Hp.
  pose proof (E_fst_beta _ _ _ _ _ _ HA' HB' Hu1 Hv1) as Hfst.
  pose proof (E_snd_beta _ _ _ _ _ _ HA' HB' Hu1 Hv1) as Hsnd.
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HB' Hu1 (E_sym _ _ _ _ _ Hfst)) as HBe.
  cbn [tm_dsubst]; split.
  - apply ocomp_tm_eq with (tm_dsubst rho u);
      [exact HTA | exact Hu' | apply E_sym, Hfst | exact (T_fst _ _ _ _ _ Hp)].
  - apply ocomp_conv with (ty_subst1 (tm_dsubst rho u) (ty_dsubst rho B));
      [exact HD | exact (wf_ty_subst1 _ _ _ _ _ HD HB' Hu1) |
       exact (wf_ty_subst1 _ _ _ _ _ HD HB' (T_fst _ _ _ _ _ Hp)) | exact HBe |].
    apply ocomp_tm_eq with (tm_dsubst rho v);
      [exact (HTB _ Hu') | exact Hv' | apply E_sym, Hsnd |].
    exact (T_conv _ _ _ _ _ (T_snd _ _ _ _ _ Hp) (TE_sym _ _ _ _ HBe)).
Qed.

(** * Abstractions of a dimension *)

Theorem ocomp_plam Delta A a0 a1 t :
  wf_ctx [] Delta -> wf_ty [] Delta (TPath A a0 a1) ->
  has_ty [] Delta (plam t) (TPath A a0 a1) ->
  (forall rho r,
     ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
     ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (tm_dsubst (dscons r rho) t)) ->
  ocompty Delta (TPath A a0 a1) /\ ocomp Delta (TPath A a0 a1) (plam t).
Proof.
  intros HG Hw Hp Hb.
  assert (Hline : forall rho r,
    ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
    ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (papp (tm_dsubst rho (plam t)) r)).
  { intros rho r; destruct (Hb rho r) as [HT Hc]; split; [exact HT |].
    pose proof (has_ty_dsubst rho _ _ _ Hp) as Hp'; cbn [ty_dsubst tm_dsubst] in Hp'.
    pose proof (E_path_beta _ _ _ _ _ _ r Hp') as Hbeta.
    pose proof (T_papp _ _ _ _ _ _ r Hp') as Hr.
    rewrite ty_dsubst1_dup, tm_dsubst1_dup in Hbeta; rewrite ty_dsubst1_dup in Hr.
    cbn [tm_dsubst]; apply ocomp_tm_eq with (tm_dsubst (dscons r rho) t);
      [exact HT | exact Hc | apply E_sym, Hbeta | exact Hr]. }
  assert (Hpc : ocomp Delta (TPath A a0 a1) (plam t)).
  { apply ocomp_path; split; [exact Hp |]; intros rho r; exact (proj2 (Hline rho r)). }
  split; [| exact Hpc].
  pose proof (wf_path_inv _ _ _ _ _ Hw) as (_ & Ha0 & Ha1).
  apply ocompty_path; split; [exact HG | split; [exact Hw | split]].
  { intros rho r; exact (proj1 (Hline rho r)). }
  destruct (Hline dvar d0) as [HT0 Hc0]; destruct (Hline dvar d1) as [HT1 Hc1].
  rewrite dctx_id in HT0, Hc0, HT1, Hc1; rewrite tm_dsubst_id in Hc0, Hc1.
  split.
  - apply ocomp_tm_eq with (papp (plam t) d0);
      [exact HT0 | exact Hc0 | exact (E_papp0 _ _ _ _ _ _ Hp) | exact Ha0].
  - apply ocomp_tm_eq with (papp (plam t) d1);
      [exact HT1 | exact Hc1 | exact (E_papp1 _ _ _ _ _ _ Hp) | exact Ha1].
Qed.
