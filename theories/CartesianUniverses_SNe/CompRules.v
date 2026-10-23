(** The semantic rules of C4-SNe's computability predicates for
    [bool], path types, path abstraction and application, the universe
    and decodings: each rule holds of the predicates at the values of
    the evaluated syntax, in every context to which a renaming leads
    ([sty], [stm]). Path application asks for the computability of the
    path type's syntactic line, which is not its normal line.
    CompCodes.v has the rules of codes.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4d1b1) of the experiment
    "Injectivity under a cubical universe" (docs/system-map.md,
    "Experiments"), following the cases of CartesianPaths_SNe's
    [fundamental] (C1b-SNe, Normalization.v). Departure: the semantic
    judgments quantify over renamings into larger contexts, since a
    value's readback names the variables of the context it is read in,
    and the fundamental lemma weakens the types of the context.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.CompPaths, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export CompPaths.
Import ListNotations.

(** * Semantic judgments over renamings *)

(** A renaming of [Γ] into [Δ] along which the environment of [Δ]
    agrees with the renamed environment of [Γ]. *)
Definition renv (xi : nat -> nat) (Gamma Delta : list ty) : Prop :=
  ren_ok xi Gamma Delta /\ erel (fun n => env Delta (fun k => k) (xi n)) (env Gamma xi).

Lemma renv_id Gamma : renv (fun n => n) Gamma Gamma.
Proof. split; [apply ren_ok_id | apply env_ext]. Qed.

Lemma renv_dshift xi Gamma Delta :
  renv xi Gamma Delta -> renv xi (dshift_ctx Gamma) (dshift_ctx Delta).
Proof.
  intros [Hr He]; split; [now apply ren_ok_dshift |]; intros n.
  eapply vrel_trans; [apply vrel_sym, (env_dshift Delta (fun k => k) (xi n)) |].
  eapply vrel_trans; [apply vrel_shift; [apply He | apply seq_refl] |].
  apply env_dshift.
Qed.

(** A type, and a term of a type, computable at their values in the
    environment of [Γ] renamed into any well-formed [Δ]. *)
Definition sty (Gamma : list ty) (A : ty) : Prop :=
  forall xi Delta, renv xi Gamma Delta -> wf_ctx Delta ->
  forall n, compty n (evalty A (env Gamma xi) dvar) Delta (ty_ren xi A).

Definition stm (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  forall xi Delta, renv xi Gamma Delta -> wf_ctx Delta ->
  forall n, comp n (evalty A (env Gamma xi) dvar) (eval t (env Gamma xi) dvar) Delta
              (ty_ren xi A) (tm_ren xi t).

Lemma trel_ev A Gamma xi : trel (evalty A (env Gamma xi) dvar) (evalty A (env Gamma xi) dvar).
Proof. apply evalty_ext; [apply env_ext | apply seq_refl]. Qed.

Lemma vrel_ev t Gamma xi : vrel (eval t (env Gamma xi) dvar) (eval t (env Gamma xi) dvar).
Proof. apply eval_ext; [apply env_ext | apply seq_refl]. Qed.

Lemma tren_ev A Gamma xi : tren dvar (evalty A (env Gamma xi) dvar) (evalty A (env Gamma xi) dvar).
Proof. apply evalty_rren, env_rren. Qed.

Lemma vren_ev t Gamma xi : vren dvar (eval t (env Gamma xi) dvar) (eval t (env Gamma xi) dvar).
Proof. apply eval_rren, env_rren. Qed.

Lemma stm_typed Gamma t A xi Delta :
  stm Gamma t A -> renv xi Gamma Delta -> wf_ctx Delta ->
  has_ty Delta (tm_ren xi t) (ty_ren xi A).
Proof. intros H Hr HD; exact (comp_typed 0 _ _ _ _ _ (H xi Delta Hr HD 1)). Qed.

(** * The rules of types *)

Lemma compty_bool Delta : wf_ctx Delta -> forall n, compty n (fun _ => RTBool) Delta TBool.
Proof.
  intros HD [| m]; [exact I |]; intros rho; unfold compty1; rewrite nty_bool by reflexivity.
  split; [apply TE_refl, W_bool, wf_ctx_dsubst, HD |].
  split; [intros s; right; reflexivity | exact I].
Qed.

Lemma sty_bool Gamma : sty Gamma TBool.
Proof. intros xi Delta _ HD; apply compty_bool, HD. Qed.

Lemma sty_U Gamma : sty Gamma (TU 0).
Proof.
  intros xi Delta _ HD [| m]; [exact I |]; intros rho; unfold compty1.
  rewrite nty_univ by reflexivity.
  split; [apply TE_refl, W_U, wf_ctx_dsubst, HD | split; [intros s; right; reflexivity | exact I]].
Qed.

Lemma sty_El Gamma a : stm Gamma a (TU 0) -> sty Gamma (TEl a).
Proof.
  intros Ha xi Delta Hr HD [| m]; [exact I |]; intros rho.
  destruct (Ha xi Delta Hr HD (S (S m)) rho) as [_ Hm].
  unfold comp1 in Hm; rewrite nty_univ in Hm by reflexivity; destruct Hm as [_ Hd].
  exact (compty_id _ _ _ _ Hd).
Qed.

Lemma sty_path Gamma A a0 a1 :
  sty (dshift_ctx Gamma) A -> stm Gamma a0 (ty_dsubst1 d0 A) ->
  stm Gamma a1 (ty_dsubst1 d1 A) -> sty Gamma (TPath A a0 a1).
Proof.
  intros HA H0 H1 xi Delta Hr HD; cbn [ty_ren].
  apply compty_path; [apply trel_ev | apply tren_ev | intros s; reflexivity | ..].
  - intros n; eapply compty_ext; [intros s; apply rteq_sym, tline_path |].
    apply HA; [apply renv_dshift, Hr | apply wf_ctx_dshift, HD].
  - intros n; eapply comp_ext;
      [intros s; apply rteq_sym, tend_path; left; reflexivity | intros s; apply req_refl |].
    rewrite <- ty_ren_dsubst1; apply H0; assumption.
  - intros n; eapply comp_ext;
      [intros s; apply rteq_sym, tend_path; right; reflexivity | intros s; apply req_refl |].
    rewrite <- ty_ren_dsubst1; apply H1; assumption.
Qed.

(** * The rules of paths *)

Lemma has_ty_ren Gamma t A xi Delta :
  has_ty Gamma t A -> ren_ok xi Gamma Delta -> wf_ctx Delta ->
  has_ty Delta (tm_ren xi t) (ty_ren xi A).
Proof. intros H; exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ H xi Delta). Qed.

(** The line of the value of a path abstraction is the value of its
    body, in the context weakened by a dimension. *)
Lemma vline_plam Gamma xi t sigma :
  req (vline (eval (plam t) (env Gamma xi) dvar) sigma)
    (eval t (env (dshift_ctx Gamma) xi) dvar sigma).
Proof.
  set (E := env Gamma xi); set (E' := env (dshift_ctx Gamma) xi).
  unfold vline, rapp; cbn [eval].
  eapply req_trans;
    [apply (eval_ext t _ (venv sigma (venv dshift E)) _ (dcomp sigma dvar));
       [apply erel_venv_comp; [apply env_ext | apply seq_refl] | intros [| n]; reflexivity
       | apply seq_refl] |].
  eapply req_trans;
    [apply (eval_ext t _ (venv sigma E') _ (dcomp sigma dvar));
       [apply erel_venv; [apply env_dshift | apply seq_refl] | apply seq_refl | apply seq_refl] |].
  eapply req_trans;
    [apply (vrel_sym _ _ (eval_nat t E' dvar sigma (env_ext _ _))); apply seq_refl |].
  apply eval_ext; [apply env_ext | apply seq_refl | apply dcomp_id_l].
Qed.

Lemma tm_dsubst_line_shift t : tm_dsubst1 (dvar 0) (tm_dsubst (dup dshift) t) = t.
Proof.
  rewrite tm_dsubst1_dup, <- (tm_dsubst_id t) at 1; rewrite tm_dsubst_id.
  etransitivity; [| apply tm_dsubst_id]; apply tm_dsubst_ext; intros [| n]; reflexivity.
Qed.

Lemma stm_plam Gamma A a0 a1 t :
  sty (dshift_ctx Gamma) A -> stm (dshift_ctx Gamma) t A ->
  has_ty Gamma (plam t) (TPath A a0 a1) -> stm Gamma (plam t) (TPath A a0 a1).
Proof.
  intros HA Ht Hp xi Delta Hr HD.
  pose proof (renv_dshift _ _ _ Hr) as Hr'; pose proof (wf_ctx_dshift _ HD) as HD'.
  pose proof (has_ty_ren _ _ _ _ _ Hp (proj1 Hr) HD) as Hp'; cbn [ty_ren tm_ren] in Hp' |- *.
  assert (HL : forall n, compty n (tline (evalty (TPath A a0 a1) (env Gamma xi) dvar))
                 (dshift_ctx Delta) (ty_ren xi A)).
  { intros n; eapply compty_ext; [intros s; apply rteq_sym, tline_path |]; apply HA; assumption. }
  apply comp_path_intro; [apply trel_ev | apply tren_ev | apply vrel_ev | intros s; reflexivity
    | exact HL | exact Hp' |].
  intros n; set (t' := tm_ren xi t).
  pose proof (Ht xi _ Hr' HD' n) as H; fold t' in H.
  eapply comp_tm_eq; [apply HL | | | exact (has_ty_line _ _ _ _ _ Hp')].
  { eapply comp_ext; [intros s; apply rteq_sym, tline_path | intros s; apply req_sym, vline_plam
      | exact H]. }
  pose proof (has_ty_dsubst dshift _ _ _ Hp') as Hps; cbn [ty_dsubst tm_dsubst] in Hps.
  pose proof (has_ty_dsubst (dup dshift) _ _ _ (stm_typed _ _ _ _ _ Ht Hr' HD')) as Hts.
  rewrite dctx_dup in Hts; fold t' in Hts.
  pose proof (E_path_beta _ _ _ _ _ (dvar 0) Hps Hts) as E.
  rewrite tm_dsubst_line_shift, line_shift in E.
  exact (E_sym _ _ _ _ E).
Qed.

(** The value of a path type at a dimension term, and of a path
    application. *)
Lemma tinst_path r Gamma xi A a0 a1 s :
  rteq (tinst r (evalty (TPath A a0 a1) (env Gamma xi) dvar) s)
    (evalty (ty_dsubst1 r A) (env Gamma xi) dvar s).
Proof.
  eapply rteq_trans; [apply tinst_at, trel_ev |].
  apply rteq_sym; eapply rteq_trans; [apply evalty_dsubst1, env_ext |].
  cbn [evalty rline]; rewrite dsubst_id; apply rteq_refl.
Qed.

Lemma vinst_papp r Gamma xi t s :
  req (vinst r (eval t (env Gamma xi) dvar) s) (eval (papp t r) (env Gamma xi) dvar s).
Proof.
  eapply req_trans; [apply vinst_at, vrel_ev |].
  cbn [eval]; rewrite dsubst_id; apply req_refl.
Qed.

(** Path application, given the syntactic line of the path type. *)
Theorem comp_path_app T v Delta A a0 a1 u r :
  trel T T -> tren dvar T T -> vrel v v -> rhd (T dvar) = 2 ->
  (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  (forall n, comp n T v Delta (TPath A a0 a1) u) ->
  forall n, comp n (tinst r T) (vinst r v) Delta (ty_dsubst1 r A) (papp u r).
Proof.
  intros HT HTr Hv Hp HL H n.
  destruct (comp_id _ _ _ _ _ _ (H (S n))) as [_ Hm].
  rewrite (nty_path_eq _ Hp) in Hm.
  pose proof (comp_dsubst n (dscons r dvar) _ _ _ _ _ (trel_tline _ HT) (vrel_vline _ Hv) Hm)
    as Hr.
  rewrite dctx_dscons_dshift, dctx_id in Hr.
  replace (tm_dsubst (dscons r dvar) (papp (tm_dshift u) (dvar 0))) with (papp u r) in Hr
    by (cbn [tm_dsubst dsubst dscons]; fold (tm_dsubst1 r (tm_dshift u));
        now rewrite tm_dsubst1_shift).
  apply comp_conv with (ty_dsubst1 r (readback_ty (rdepth (T dvar)) (tline T))); [exact Hr |].
  apply ty_eq_line, TE_sym, line_eq0; assumption.
Qed.

Lemma stm_papp Gamma A a0 a1 t r :
  sty (dshift_ctx Gamma) A -> stm Gamma t (TPath A a0 a1) ->
  stm Gamma (papp t r) (ty_dsubst1 r A).
Proof.
  intros HA Ht xi Delta Hr HD n; cbn [tm_ren]; rewrite ty_ren_dsubst1.
  apply comp_ext with (tinst r (evalty (TPath A a0 a1) (env Gamma xi) dvar))
    (vinst r (eval t (env Gamma xi) dvar));
    [intros s; apply tinst_path | intros s; apply vinst_papp |].
  eapply comp_path_app; [apply trel_ev | apply tren_ev | apply vrel_ev | reflexivity | |].
  - intros m; eapply compty_ext; [intros s; apply rteq_sym, tline_path |].
    apply HA; [apply renv_dshift, Hr | apply wf_ctx_dshift, HD].
  - intros m; pose proof (Ht xi Delta Hr HD m) as H; cbn [ty_ren] in H; exact H.
Qed.
