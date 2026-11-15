(** A well-typed term of C5 is tied (GluingTie.v's [gtie]) to its evaluation at
    its context's environment ([gtie_eval]). Part (n5d2) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingTieEval.v
    (CartesianUniverses), unchanged but for its system.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingEnvStage.
From Loquat.CartesianTarget Require Import NfOfNbe NbeSemComplete NbeElPrem NbeSimClo NbeRenLaws NbeNeApp.
Import ListNotations.

(** The environment of a context renamed is the context's environment at the renamed variables. *)
Lemma cenv_ctx_ren xi Gamma : forall zeta, ceenv (cenv_ren xi (cenv_ctx Gamma zeta)) (cenv_ctx Gamma (fun k => xi (zeta k))).
Proof.
  induction Gamma as [| A Gamma IH]; intros zeta [| k]; try (intros m s; cbn; apply req_refl);
    [| exact (IH _ k)].
  exact (comp_eq_trans _ _ _ (comp_eq_ren_reflect xi A (cenv_ctx Gamma (fun k => zeta (S k))) dvar (var (zeta 0)))
    (creflect_ext _ _ _ _ _ _ (IH _) (seq_refl _))).
Qed.

Theorem gtie_eval Delta v A : wf_ctx [] Delta -> has_ty [] Delta v A ->
  gtie Delta A v (ceval v (cenv_id Delta) dvar).
Proof.
  intros HD Hv tau xi Theta Hxi HT.
  pose proof (wf_ctx_dsubst tau _ HD) as HG0.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hv tau) as Hv0; cbn [map] in Hv0.
  set (G0 := dctx tau Delta) in *.
  assert (Cs : csctx G0 dvar) by exact (csem_ctx_csctx _ _ _ (csem_ctx_of _ _ HG0) (csat_nil _)).
  pose proof (cereg_cenv_ctx G0 xi) as Ga.
  assert (Gb : cereg (fun k => cenv_id Theta (xi k))) by (intros k; apply cereg_cenv_ctx).
  assert (Gc : cereg (cenv_shift tau (cenv_ctx Delta xi))) by (apply cereg_shift, cereg_cenv_ctx).
  (* The renamed identity environment and the staged one are related at the staged context. *)
  pose proof (csub_per_var_id _ _ _ _ Ga Gb (cenv_per_ren G0 Theta HG0 xi Hxi)) as P1.
  pose proof (csub_per_var_id _ _ _ _ Ga Gc (cenv_per_stage tau Delta HD xi)) as P2.
  pose proof (csub_per_trans _ _ Cs _ _ _ _ _ _ Gb Ga Gc (csub_per_sym _ _ Cs _ _ _ _ Ga Gb P1) P2) as P.
  pose proof (proj2 (csem_of_has _ _ _ Hv0) _ _ _ _ _ (csat_nil dvar) Gb Gc P) as Q.
  rewrite ty_subst_id, tm_subst_id in Q.
  pose proof (cereg_cenv_ctx Theta (fun k => k)) as GT.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GD.
  apply (proj2 (cper_ty_ren _ _ _ _ _ _ GT)).
  refine (cper_l_sim _ _ _ _ _ _ Gb (creg_eval _ _ _ GT) (csim_ren_eval _ _ _ _) _).
  pose proof (cper_csim_r _ _ _ _ _ _ (ceval v (cenv_shift tau (cenv_ctx Delta xi)) tau) Gb (creg_eval _ _ _ Gb)
    (creg_eval _ _ _ Gc) (csim_refl _) (csim_dsubst _ _ _) Q) as Q1.
  refine (cper_r_eq _ _ _ _ _ _ Gb _ _ Q1).
  - exact (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ GD))).
  - refine (comp_eq_trans _ _ _ _ (comp_eq_sym _ _ (comp_eq_trans _ _ _
      (comp_eq_ren _ _ _ (comp_eq_shift_eval _ _ _ _ GD)) (comp_eq_ren_eval _ _ _ _)))).
    apply comp_eq_eval; [| intros n; reflexivity].
    refine (ceenv_trans _ _ _ (ceenv_shift _ _ _ (ceenv_sym _ _ (cenv_ctx_ren xi Delta (fun k => k)))) _).
    refine (ceenv_trans _ _ _ (ceenv_shift _ _ _ (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ GD)))) _).
    refine (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_ren_shift _ _ _ _ GD)) _).
    exact (ceenv_ren _ _ _ (ceenv_shift_seq _ _ _ GD (dcomp_id_r _))).
Qed.

(** The variable of a one-variable context is tied to its evaluation. *)
Example gtie_eval_var : gtie [TBool] TBool (var 0) (ceval (var 0) (cenv_id [TBool]) dvar).
Proof. apply gtie_eval; repeat constructor. Qed.
