(** The semantic rules of C4-SNe's computability predicates that read
    the environment or the model: variables, by reflection of the
    environment's values; booleans and [if], whose neutral case is
    reflected and whose other cases hold at every later stage by the
    model of Model.v; and conversion and equal terms, whose values the
    model equates.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4d1b2) of the experiment
    "Injectivity under a cubical universe" (docs/system-map.md,
    "Experiments"), following the cases of variables and [if] of
    CartesianPaths_SNe's [fundamental] (C1b-SNe, Normalization.v).
    Departure: a scrutinee equal to [true] at one stage is [true] at
    every later one by the model, where C1b-SNe's evaluation recurs on
    the syntax at each stage.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.CompCodes,
    CartesianUniverses_SNe.Completeness, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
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
  intros [He Hg]; split; [apply erel_venv; [exact He | apply seq_refl] |].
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

(** * Variables and booleans *)

Theorem stm_var Gamma n A : wf_ctx Gamma -> in_ctx Gamma n A -> sty Gamma A -> stm Gamma (var n) A.
Proof.
  intros HG Hn HA xi Delta Hr HD [| m]; [exact I |].
  apply reflect; [apply trel_ev | apply env_ext | apply (proj2 (env_good _ HG xi) _ _ Hn)
    | apply HA; assumption |].
  intros rho; right; cbn [tm_ren tm_dsubst].
  pose proof (T_var _ _ _ HD (proj1 Hr _ _ Hn)) as Hv.
  split; [exact (has_ty_dsubst rho _ _ _ Hv) |].
  exists (var (xi n)); split; [apply E_refl, (has_ty_dsubst rho _ _ _ Hv) |].
  unfold vshift, tshift; cbn [eval]; apply env_lookup, Hn.
Qed.

Lemma stm_true Gamma : stm Gamma ttrue TBool.
Proof.
  intros xi Delta _ HD [| m]; [exact I |]; intros rho.
  split; [apply T_true, wf_ctx_dsubst, HD |].
  unfold comp1; rewrite nty_bool by reflexivity; apply E_refl, T_true, wf_ctx_dsubst, HD.
Qed.

Lemma stm_false Gamma : stm Gamma tfalse TBool.
Proof.
  intros xi Delta _ HD [| m]; [exact I |]; intros rho.
  split; [apply T_false, wf_ctx_dsubst, HD |].
  unfold comp1; rewrite nty_bool by reflexivity; apply E_refl, T_false, wf_ctx_dsubst, HD.
Qed.

(** * The eliminator of booleans *)

Theorem stm_if Gamma C u v1 v2 :
  wf_ctx Gamma -> wf_ty Gamma C -> has_ty Gamma u TBool -> has_ty Gamma v1 C ->
  has_ty Gamma v2 C -> sty Gamma C -> stm Gamma u TBool -> stm Gamma v1 C -> stm Gamma v2 C ->
  stm Gamma (tif (ty_ren S C) u v1 v2) C.
Proof.
  intros HG HCw Hut H1t H2t HC Hu H1 H2 xi Delta Hr HD [| m]; [exact I |].
  pose proof (T_if _ _ _ _ _ HCw Hut H1t H2t) as Hif.
  set (E := env Gamma xi); set (T := evalty C E dvar).
  set (b := eval u E dvar); set (w1 := eval v1 E dvar); set (w2 := eval v2 E dvar).
  pose proof (has_ty_typed _ _ _ _ _ Hif (env_good _ HG xi)) as Hty.
  pose proof (has_ty_typed _ _ _ _ _ Hut (env_good _ HG xi)) as Htb.
  apply reflect; [apply trel_ev | apply vrel_ev | exact Hty | apply HC; assumption |].
  intros rho.
  cbn [tm_ren]; rewrite ty_ren_up_shift; cbn [tm_dsubst];
    rewrite (ty_dsubst_ren (ty_ren xi C) rho S).
  set (C' := ty_dsubst rho (ty_ren xi C)); set (u' := tm_dsubst rho (tm_ren xi u)).
  set (v1' := tm_dsubst rho (tm_ren xi v1)); set (v2' := tm_dsubst rho (tm_ren xi v2)).
  pose proof (has_ty_dsubst rho _ _ _ (has_ty_ren _ _ _ _ _ Hif (proj1 Hr) HD)) as Hif'.
  cbn [tm_ren] in Hif'; rewrite ty_ren_up_shift in Hif'; cbn [tm_dsubst] in Hif';
    rewrite (ty_dsubst_ren (ty_ren xi C) rho S) in Hif'.
  pose proof (has_ty_wf _ _ _ Hif') as HCw'.
  pose proof (has_ty_dsubst rho _ _ _ (stm_typed _ _ _ _ _ H1 Hr HD)) as Ht1.
  pose proof (has_ty_dsubst rho _ _ _ (stm_typed _ _ _ _ _ H2 Hr HD)) as Ht2.
  (* the scrutinee at this stage *)
  destruct (Hu xi Delta Hr HD 1 rho) as [_ Hb].
  unfold comp1 in Hb; rewrite nty_bool in Hb by reflexivity.
  change (tm_eq (dctx rho Delta) u' (rnf (b (dcomp dvar rho))) TBool) in Hb.
  pose proof (Htb (dcomp dvar rho)) as Hb0; change (rtyped RTBool (b (dcomp dvar rho))) in Hb0.
  destruct (b (dcomp dvar rho)) as [c | f | Y] eqn:Eb; [| destruct Hb0 | destruct Hb0].
  cbn [rnf] in Hb.
  set (N := ifneu (evalty (ty_ren S C) (econs vdummy E) dvar) w1 w2).
  assert (Ev : forall s, req (vshift rho (eval (tif (ty_ren S C) u v1 v2) E dvar) s)
                 (rif (b (dcomp s rho)) (w1 (dcomp s rho)) (w2 (dcomp s rho)) (N (dcomp s rho))))
    by (intros s; apply req_refl).
  assert (Hc1 : forall n, compty n (tshift rho T) (dctx rho Delta) C')
    by (intros n; exact (compty_dsubst n rho _ _ _ (trel_ev _ _ _) (HC xi Delta Hr HD n))).
  assert (Hw1 : forall n, comp n (tshift rho T) (vshift rho w1) (dctx rho Delta) C' v1')
    by (intros n; exact (comp_dsubst n rho _ _ _ _ _ (trel_ev _ _ _) (vrel_ev _ _ _)
                           (H1 xi Delta Hr HD n))).
  assert (Hw2 : forall n, comp n (tshift rho T) (vshift rho w2) (dctx rho Delta) C' v2')
    by (intros n; exact (comp_dsubst n rho _ _ _ _ _ (trel_ev _ _ _) (vrel_ev _ _ _)
                           (H2 xi Delta Hr HD n))).
  destruct (rif_cases c (w1 (dcomp dvar rho)) (w2 (dcomp dvar rho)) (N (dcomp dvar rho)))
    as [(-> & _) | [(-> & _) | Eneu]].
  - (* [true] here, and so at every later stage *)
    left; apply comp_id.
    apply comp_ext with (T := tshift rho T) (v := vshift rho w1); [intros s; apply rteq_refl | |].
    { intros s; eapply req_trans; [| apply req_sym, Ev].
      apply req_sym; eapply req_trans;
        [apply (rif_req _ (RNf ttrue) _ (w1 (dcomp s rho))
           _ (w2 (dcomp s rho)) _ (N (dcomp s rho)));
           [exact (eval_later Gamma xi Delta u ttrue TBool rho HD Hr Hb s) | apply req_refl
           | apply req_refl | intros; apply req_refl] |].
      apply req_refl. }
    apply comp_tm_eq with v1'; [apply Hc1 | apply Hw1 | | exact Hif'].
    apply E_sym; eapply E_trans;
      [apply (E_if _ C' C' u' ttrue v1' v1' v2' v2');
         [apply TE_refl, HCw' | exact Hb | apply E_refl, Ht1 | apply E_refl, Ht2] |].
    apply E_if_true; assumption.
  - (* [false] here, and so at every later stage *)
    left; apply comp_id.
    apply comp_ext with (T := tshift rho T) (v := vshift rho w2); [intros s; apply rteq_refl | |].
    { intros s; eapply req_trans; [| apply req_sym, Ev].
      apply req_sym; eapply req_trans;
        [apply (rif_req _ (RNf tfalse) _ (w1 (dcomp s rho))
           _ (w2 (dcomp s rho)) _ (N (dcomp s rho)));
           [exact (eval_later Gamma xi Delta u tfalse TBool rho HD Hr Hb s) | apply req_refl
           | apply req_refl | intros; apply req_refl] |].
      apply req_refl. }
    apply comp_tm_eq with v2'; [apply Hc1 | apply Hw2 | | exact Hif'].
    apply E_sym; eapply E_trans;
      [apply (E_if _ C' C' u' tfalse v1' v1' v2' v2');
         [apply TE_refl, HCw' | exact Hb | apply E_refl, Ht1 | apply E_refl, Ht2] |].
    apply E_if_false; assumption.
  - (* neutral here: the value reflects the [if] of the normal forms *)
    right; split; [exact Hif' |].
    set (T' := evalty (ty_ren S C) (econs vdummy E) dvar); set (r' := dcomp dvar rho).
    assert (HT' : forall s, rteq (T' s) (T s))
      by (intros s; exact (evalty_ren C S (econs vdummy E) dvar
                             (erel_econs _ _ _ _ vrel_dummy (env_ext _ _)) s s (seq_refl _))).
    assert (Hs : forall s, seq (dcomp s r') (dcomp s rho))
      by (intros s n; unfold r', dcomp; rewrite dsubst_id; reflexivity).
    assert (ET : forall s, rteq (tshift r' T' s) (tshift rho T s))
      by (intros s; eapply rteq_trans; [apply HT' | apply trel_ev, Hs]).
    assert (Ew : forall w, vrel w w -> forall s, req (vshift r' w s) (vshift rho w s))
      by (intros w Hw s; apply Hw, Hs).
    set (k := S (rdepth (T' r') + vdepth (w1 r') + vdepth (w2 r'))).
    assert (Ek : rdepth (T' r') = rdepth (T r')) by apply rdepth_rteq, HT'.
    exists (tif (ty_ren S (readback_ty k (tshift r' T'))) c
              (readback k (tshift r' T') (vshift r' w1))
              (readback k (tshift r' T') (vshift r' w2))).
    split.
    + apply E_if; [| exact Hb | |].
      * rewrite (readback_ty_ext k _ _ ET).
        apply reify_ty_all; [apply tren_shift, tren_ev | apply Hc1 |].
        unfold tfuel, k; change (tshift rho T dvar) with (T r'); lia.
      * rewrite (readback_ext k _ _ _ _ ET (Ew w1 (vrel_ev _ _ _))).
        apply reify_all; [apply tren_shift, tren_ev | apply vren_shift, vren_ev | apply Hc1
          | apply Hw1 |].
        unfold fuel, k; change (tshift rho T dvar) with (T r');
          change (vshift rho w1 dvar) with (w1 r'); lia.
      * rewrite (readback_ext k _ _ _ _ ET (Ew w2 (vrel_ev _ _ _))).
        apply reify_all; [apply tren_shift, tren_ev | apply vren_shift, vren_ev | apply Hc1
          | apply Hw2 |].
        unfold fuel, k; change (tshift rho T dvar) with (T r');
          change (vshift rho w2 dvar) with (w2 r'); lia.
    + eapply req_trans; [apply Ev |]; rewrite Eb, Eneu; unfold N, ifneu.
      apply rreflect_rteq, HT'.
Qed.
