(** The semantic rules of [Π] in C1c's completeness model: congruence
    of λ and of application, β and η (NbeSemJudg.v states the
    judgments, NbeSemForm.v the rule of [Π] formation).

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47), where semantic typing justifies the typing
    and equality rules. Departures:
    - Evaluation takes a fuel, so a redex and its reduct are related
      through the cofinal order (NbeBeta.v).
    - The rule of application asks the family's validity: the
      judgments are closed under substitution (NbeSubst.v), so the
      family at the argument, [B[u·τ]] under [ρ], is related to [B[up
      τ]] under the argument consed to [ρ] only through the family's
      judgment (NbeSemMotive.v), and [Π]'s validity does not give it.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeBeta, CartesianPiSigma.NbeSemMotive,
    CartesianPiSigma.NbeSemVar, CartesianPiSigma.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export NbeBeta NbeSemMotive.
From Loquat.CartesianPiSigma Require Import SubstLaws NbeSemVar.
Import ListNotations.

Lemma ccof_refl c : ccof c c.
Proof. split; apply cle_refl. Qed.

(** * The family at an argument *)

Lemma csem_wf_subst1 phi Gamma A B u :
  csem_wf_ty phi (A :: Gamma) B -> csem_has_ty phi Gamma u A ->
  csem_wf_ty phi Gamma (ty_subst1 u B).
Proof.
  intros HB Hu; split; [exact (proj1 (proj1 Hu)) |]; intros delta tau rho tau' rho' Hs G G' E.
  rewrite !ty_subst_subst1, !ty_subst1_up.
  exact (csem_motive_scons _ _ _ _ _ _ _ _ _ _ _ _ HB Hs G G' E (proj2 Hu _ _ _ _ _ Hs G G' E)).
Qed.

(** The family under the evaluated argument consed to the environment
    is its instance at the argument. *)
Lemma csem_family_at phi Gamma A B u delta tau rho tau' rho' :
  csem_wf_ty phi (A :: Gamma) B -> csem_has_ty phi Gamma u A ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cteq (ty_subst (up tau) B) (ccons (ceval (tm_subst tau u) rho delta) rho) delta
    (ty_subst tau (ty_subst1 u B)) rho delta.
Proof.
  intros HB Hu Hs G G' E.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 Hu) _ Hs) G G' E) as El.
  rewrite ty_subst_subst1, ty_subst1_up.
  exact (csem_motive _ _ _ _ _ _ _ _ _ _ _ _ HB Hs G G El (proj2 Hu _ _ _ _ _ Hs G G El)).
Qed.

(** * Congruence *)

Theorem csem_lam phi Gamma A B t t' :
  csem_wf_ty phi Gamma A -> csem_tm_eq phi (A :: Gamma) t t' B ->
  csem_tm_eq phi Gamma (lam t) (lam t') (TPi A B).
Proof.
  intros HA (HB & H); split; [exact (csem_ty_pi _ _ _ _ _ _ HA HB) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  intros xi sigma a a' Ha.
  destruct (csem_kripke _ _ _ _ _ _ _ xi sigma Hs G G' E) as (Hs1 & G1 & G1' & E1).
  destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (Ga : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by cregs.
  assert (Ga' : cereg (ccons a' (cenv_ren xi (cenv_shift sigma rho')))) by cregs.
  pose proof (H _ _ _ _ _ Hs1 Ga Ga' (csub_per_up _ _ _ _ _ _ _ _ _ G1 G1' E1 Ha)) as P.
  refine (cper_ext _ _ _ _ _ _ _ _ _ Ga Ga (ceenv_refl _) (seq_refl _)
            (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ xi sigma rho delta G))
               (comp_eq_refl a))
            (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ xi sigma rho' delta G'))
               (comp_eq_refl a'))
            (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))) Ra)
            (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G'))) Ra') _).
  refine (cper_cle _ _ _ _ _ _ _ _ Ga Ga (cenv_cof_refl _)
            (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1 Ra)) (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1' Ra'))
            (creg_app _ _ (creg_eval _ _ _ G1) Ra) (creg_app _ _ (creg_eval _ _ _ G1') Ra') P).
Qed.

Theorem csem_app phi Gamma A B t t' u u' :
  csem_wf_ty phi (A :: Gamma) B ->
  csem_tm_eq phi Gamma t t' (TPi A B) -> csem_tm_eq phi Gamma u u' A ->
  csem_tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B).
Proof.
  intros HB Ht Hu.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  split; [exact (csem_wf_subst1 _ _ _ _ _ HB Huu) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj2 Ht _ _ _ _ _ Hs G G' E) as Pf; cbn [ty_subst] in Pf.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pa.
  destruct (cper_reg _ _ _ _ _ Pf) as (Rf & Rg); destruct (cper_reg _ _ _ _ _ Pa) as (Ra & Ra').
  assert (Gi : cereg (cenv_ren (fun n => n) rho)) by cregs.
  assert (Ga : cereg (ccons (ceval (tm_subst tau u) rho delta) rho)) by cregs.
  pose proof (cper_ext _ _ _ _ _ _ _ _ _ G Gi (ceenv_sym _ _ (ceenv_ren_id rho)) (seq_refl _)
                (comp_eq_refl _) (comp_eq_refl _) Ra Ra' Pa) as Pa1.
  pose proof (cper_pi_app _ _ _ _ _ _ (fun n => n) _ _ G Pf Pa1) as P.
  apply (cper_teq _ _ _ _ _ _ _ _ (csem_family_at _ _ _ _ _ _ _ _ _ _ HB Huu Hs G G' E)).
  cbn [tm_subst].
  refine (cper_cle _ _ _ _ _ _ _ _ Ga Ga (cenv_cof_refl _)
            (ccof_sym _ _ (ccof_eval_app _ _ _ _ G)) (ccof_sym _ _ (ccof_eval_app _ _ _ _ G'))
            (creg_eval _ _ _ G) (creg_eval _ _ _ G') _).
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ Ga _ (seq_refl _) _ _
            (creg_app _ _ Rf Ra) (creg_app _ _ Rg Ra') P); [cregs | | |].
  - apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren_id].
  - apply comp_eq_app; [exact (ceenv_ren_id (fun _ => ceval (tm_subst tau t) rho delta) 0)
                       | apply comp_eq_refl].
  - apply comp_eq_app; [exact (ceenv_ren_id (fun _ => ceval (tm_subst tau' t') rho' delta) 0)
                       | apply comp_eq_refl].
Qed.

(** * β and η *)

Theorem csem_app_beta phi Gamma A B t u :
  csem_wf_ty phi Gamma A -> csem_has_ty phi (A :: Gamma) t B -> csem_has_ty phi Gamma u A ->
  csem_tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B).
Proof.
  intros _ Ht Hu; split; [exact (csem_wf_subst1 _ _ _ _ _ (proj1 Ht) Hu) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pa; destruct (cper_reg _ _ _ _ _ Pa) as (Ra & _).
  assert (Ga : cereg (ccons (ceval (tm_subst tau u) rho delta) rho)) by cregs.
  pose proof (proj2 Ht _ _ _ _ _ Hs Ga G' (csub_per_up_l _ _ _ _ _ _ _ _ _ G G' E Pa)) as P.
  apply (cper_teq _ _ _ _ _ _ _ _ (csem_family_at _ _ _ _ _ _ _ _ _ _ (proj1 Ht) Hu Hs G G' E)).
  cbn [tm_subst]; rewrite tm_subst_subst1, tm_subst1_up.
  exact (cper_cle _ _ _ _ _ _ _ _ Ga Ga (cenv_cof_refl _)
           (ccof_sym _ _ (ccof_eval_beta _ _ _ _ G)) (ccof_refl _)
           (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
Qed.

Theorem csem_lam_eta phi Gamma A B t :
  csem_has_ty phi Gamma t (TPi A B) ->
  csem_tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B).
Proof.
  intros (HP & H); split; [exact HP |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as (Rf & _ & P); cbn [ty_subst] in P |- *.
  cbn [tm_subst]; rewrite tm_subst_ren; change (fun n => up tau' (S n)) with (fun n => tm_ren S (tau' n)).
  rewrite <- tm_ren_subst; cbn [up scons].
  split; [exact Rf | split; [apply creg_eval, G' |]].
  intros xi sigma a a' Ha.
  set (r := tm_subst tau' t); set (rho1 := cenv_ren xi (cenv_shift sigma rho')).
  set (f := ceval (tm_subst tau t) rho delta).
  assert (G1 : cereg rho1) by (unfold rho1; cregs).
  assert (Ra' : creg a') by apply (cper_reg _ _ _ _ _ Ha).
  assert (Ga : cereg (ccons a' rho1)) by cregs.
  assert (Rl : creg (capp (cren xi (comp_shift sigma f)) a))
    by (apply creg_app; [apply creg_ren, creg_shift, creg_eval, G | apply (cper_reg _ _ _ _ _ Ha)]).
  pose proof (P xi sigma a a' Ha) as Q.
  set (rhoL := ccons a (cenv_ren xi (cenv_shift sigma rho))).
  assert (GL : cereg rhoL) by (unfold rhoL; destruct (cper_reg _ _ _ _ _ Ha); cregs).
  set (w := app (tm_ren S r) (var 0)).
  assert (RF : creg (ceval (tm_ren S r) (ccons a' rho1) (dcomp sigma delta)))
    by (apply creg_eval, Ga).
  (* The right side: from the shifted λ to the λ under the shifted
     environment, its body, the application of the renamed function to
     the argument, and the function under the shifted environment. *)
  refine (cper_ext _ rhoL rhoL _ _ _ (capp (ceval (lam w) rho1 (dcomp sigma delta)) a') _ _ GL GL
            (ceenv_refl _) (seq_refl _) (comp_eq_refl _)
            (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ xi sigma rho' delta G'))
               (comp_eq_refl a')) Rl _ _).
  { apply creg_app; [apply creg_ren, creg_shift, creg_eval, G' | exact Ra']. }
  refine (cper_cle _ rhoL rhoL _ _ (capp (ceval (tm_ren S r) (ccons a' rho1) (dcomp sigma delta)) a')
            _ _ GL GL (cenv_cof_refl _) (ccof_refl _) _ Rl (creg_app _ _ (creg_eval _ _ _ G1) Ra') _).
  { eapply ccof_trans;
      [exact (ccof_app _ _ _ _ RF RF Ra' (creg_eval (var 0) _ (dcomp sigma delta) Ga) (ccof_refl _)
                (ccof_sym _ _ (ccof_var 0 _ _ Ga))) |].
    eapply ccof_trans; [exact (ccof_sym _ _ (ccof_eval_app _ _ _ _ Ga)) |].
    exact (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1 Ra')). }
  refine (cper_csim _ _ _ _ _ _ _ GL Rl (creg_app _ _ RF Ra') (csim_refl _) _ _).
  { intros m s; apply (proj1 (proj2 (eval_sim m))); [apply eval_ren_sim | apply vsim_refl]. }
  exact (cper_ext _ _ _ _ _ _ _ _ _ GL GL (ceenv_refl _) (seq_refl _) (comp_eq_refl _)
           (comp_eq_app _ _ _ _ (comp_eq_eval_kripke _ xi sigma rho' delta G') (comp_eq_refl a'))
           Rl (creg_app _ _ (creg_eval _ _ _ G1) Ra') Q).
Qed.

(** * Examples *)

(** The identity on [bool] is a function from [bool] to [bool]. *)
Example csem_lam_id : csem_has_ty nil nil (lam (var 0)) (TPi TBool TBool).
Proof. apply csem_lam; [apply csem_bool, csem_ctx_nil | exact csem_var_bool]. Qed.
