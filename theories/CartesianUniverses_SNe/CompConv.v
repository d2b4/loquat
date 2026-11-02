(** The environments and conversion of C4-SNe's computability
    predicates: the values of variables, the tail of a renaming between
    related contexts, and evaluation at later stages; and equal types
    and equal terms, along renamings and under the predicates, which
    give conversion of the semantic judgments and their closure under
    equal terms. CompEnv.v's semantic rules read them.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4d1b2) of the experiment
    "Injectivity under a cubical universe" (docs/system-map.md,
    "Experiments"), following the cases of variables and conversion of
    CartesianPaths_SNe's [fundamental] (C1b-SNe, Normalization.v).

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.CompCodes,
    CartesianUniverses_SNe.Completeness, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export CompCodes Completeness.
Import ListNotations.

(** * Environments *)

(** The value of a variable reflects it at its type. *)
Lemma env_lookup Gamma xi n A :
  in_ctx Gamma n A ->
  forall s, req (env Gamma xi n s) (rreflect (evalty A (env Gamma xi) dvar s) (var (xi n))).
Proof.
  intros H; revert xi; induction H as [Gamma A | Gamma A B n H IH]; intros xi s; cbn [env econs].
  - apply rreflect_rteq, rteq_sym,
      (evalty_ren _ S (env (A :: Gamma) xi) dvar (env_ext _ _) s s (seq_refl _)).
  - eapply req_trans; [apply IH |].
    apply rreflect_rteq, rteq_sym,
      (evalty_ren _ S (env (B :: Gamma) xi) dvar (env_ext _ _) s s (seq_refl _)).
Qed.

Lemma renv_tail xi B Gamma Delta :
  renv xi (B :: Gamma) Delta -> renv (fun n => xi (S n)) Gamma Delta.
Proof.
  intros [Hr He]; split; [| intros n; apply (He (S n))].
  intros n A HA; rewrite <- ty_ren_comp; apply Hr; now constructor.
Qed.

(** An environment at a later stage fits the context at that stage. *)
Lemma good_dsubst Delta E rho :
  good Delta E dvar -> good (dctx rho Delta) (venv rho E) dvar.
Proof.
  intros (He & Hr & Hg); split; [apply erel_venv; [exact He | apply seq_refl] |].
  split; [apply eren_venv with dvar; [exact Hr | apply seq_sym, seq_ren_id] |].
  intros n B HB s; destruct (in_ctx_dsubst_inv _ _ _ _ HB) as (A & HA & ->).
  eapply rtyped_rteq'; [apply (Hg _ _ HA (dcomp s rho)) |].
  eapply rteq_trans; [apply (evalty_nat A E dvar rho He s s (seq_refl _)) |].
  apply rteq_sym; eapply rteq_trans;
    [apply (evalty_dsubst A (venv rho E) dvar rho (erel_venv _ _ _ _ He (seq_refl _)) s s
              (seq_refl _)) |].
  apply evalty_ext; [apply erel_venv; [exact He | apply seq_refl] | | apply seq_refl].
  intros k; rewrite (dcomp_id_l rho k), (dcomp_id_r rho k); reflexivity.
Qed.

(** A term equal to [u] at a stage [ρ] has, at every stage after [ρ],
    the value of [u] in the model. *)
Lemma eval_later Gamma xi Delta t u A rho :
  wf_ctx Delta -> renv xi Gamma Delta ->
  tm_eq (dctx rho Delta) (tm_dsubst rho (tm_ren xi t)) u A ->
  forall s, req (eval t (env Gamma xi) dvar (dcomp s rho))
              (eval u (venv rho (env Delta (fun k => k))) dvar s).
Proof.
  intros HD [_ Hc] H s; set (E := env Delta (fun k => k)).
  pose proof (good_dsubst _ _ rho (env_good _ HD (fun k => k))) as Hg.
  destruct (proj2 (proj2 (proj2 (proj2 fundamental_model))) _ _ _ _ H _ _ Hg) as (_ & _ & Ht).
  eapply req_trans; [| apply Ht].
  apply req_sym; eapply req_trans;
    [apply (eval_dsubst _ _ dvar rho (erel_venv _ _ _ _ (env_ext _ _) (seq_refl _)));
     apply seq_refl |].
  eapply req_trans;
    [apply (eval_ext _ (venv rho E) (venv rho E) _ (dcomp rho dvar));
       [apply erel_venv; [apply env_ext | apply seq_refl]
       | intros k; rewrite (dcomp_id_l rho k), (dcomp_id_r rho k); reflexivity
       | apply seq_refl] |].
  eapply req_trans; [apply (vrel_sym _ _ (eval_nat _ E dvar rho (env_ext _ _))), seq_refl |].
  eapply req_trans; [apply (eval_ren t xi E dvar (env_ext _ _)), seq_refl |].
  apply eval_ext; [exact Hc | apply seq_refl | apply seq_refl].
Qed.

(** * Equal types and equal terms *)

Lemma ty_eq_env Gamma A B xi :
  ty_eq Gamma A B ->
  forall s, rteq (evalty A (env Gamma xi) dvar s) (evalty B (env Gamma xi) dvar s).
Proof.
  intros H; apply (proj1 (proj2 (proj2 (proj2 fundamental_model))) _ _ _ H), env_good.
  exact (proj1 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ H).
Qed.

Lemma tm_eq_env Gamma t u A xi :
  tm_eq Gamma t u A ->
  forall s, req (eval t (env Gamma xi) dvar s) (eval u (env Gamma xi) dvar s).
Proof.
  intros H; apply (proj2 (proj2 (proj2 (proj2 fundamental_model))) _ _ _ _ H), env_good.
  exact (proj2 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ _ H).
Qed.

Lemma ty_eq_ren Gamma A B xi Delta :
  ty_eq Gamma A B -> ren_ok xi Gamma Delta -> wf_ctx Delta ->
  ty_eq Delta (ty_ren xi A) (ty_ren xi B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_ren))) _ _ _ H xi Delta). Qed.

Lemma tm_eq_ren Gamma t u A xi Delta :
  tm_eq Gamma t u A -> ren_ok xi Gamma Delta -> wf_ctx Delta ->
  tm_eq Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A).
Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ H xi Delta). Qed.

Lemma sty_conv Gamma A B : ty_eq Gamma A B -> sty Gamma A -> sty Gamma B.
Proof.
  intros E H xi Delta Hr HD n.
  apply compty_ext with (evalty A (env Gamma xi) dvar); [intros s; apply ty_eq_env, E |].
  exact (compty_conv _ _ _ _ _ (H xi Delta Hr HD n) (ty_eq_ren _ _ _ _ _ E (proj1 Hr) HD)).
Qed.

Lemma stm_conv Gamma t A B : ty_eq Gamma A B -> stm Gamma t A -> stm Gamma t B.
Proof.
  intros E H xi Delta Hr HD n.
  apply comp_ext with (T := evalty A (env Gamma xi) dvar) (v := eval t (env Gamma xi) dvar);
    [intros s; apply ty_eq_env, E | intros s; apply req_refl |].
  exact (comp_conv _ _ _ _ _ _ _ (H xi Delta Hr HD n) (ty_eq_ren _ _ _ _ _ E (proj1 Hr) HD)).
Qed.

Lemma stm_tm_eq Gamma t u A : sty Gamma A -> stm Gamma t A -> tm_eq Gamma t u A -> stm Gamma u A.
Proof.
  intros HA H E xi Delta Hr HD n.
  pose proof (tm_eq_ren _ _ _ _ _ _ E (proj1 Hr) HD) as E'.
  apply comp_ext with (T := evalty A (env Gamma xi) dvar) (v := eval t (env Gamma xi) dvar);
    [intros s; apply rteq_refl | intros s; apply (tm_eq_env _ _ _ _ _ E) |].
  apply comp_tm_eq with (tm_ren xi t); [apply HA; assumption | apply H; assumption | exact E' |].
  exact (proj2 (tm_eq_typed _ _ _ _ E')).
Qed.
