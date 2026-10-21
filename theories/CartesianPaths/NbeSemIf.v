(** The rules of C1b's judgments for its booleans' dependent [if], in
    the semantic judgments of NbeSemantic.v: its typing, its
    congruence, and its equations at [true] and [false].

    Source: Written here, following CartesianPaths_SNe's Completeness.v
    (C1b-SNe), whose source is Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4
    (Theorem 6.7, p. 29). Departures from C1b-SNe:
    - The motive binds a term variable, and a stuck [if] reads it back
      at the neutral [var 0], so the congruence reads the motive at
      that variable, with the environment renamed past it.
    - Equal scrutinees read equal only at the stages that satisfy the
      hypotheses, so the congruence uses that a type read at a stage
      depends only on its environment's readings at later stages.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeSemantic, CartesianPaths.EvalRen,
    CartesianPaths.Fundamental, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export NbeSemantic.
From Loquat.CartesianPaths Require Import EvalRen Fundamental.
Import ListNotations.

(** * The motive at a variable *)

Lemma rnat_ren xi s tau a b : rnat s tau a b -> rnat s tau (rd_ren xi a) (rd_ren xi b).
Proof.
  revert tau a b; induction s as [| s IH]; intros tau a b H.
  - intros c Hc E; destruct a as [t | f]; simpl in E; [| discriminate].
    injection E as E.
    assert (t = c) by (destruct Hc as [-> | ->]; destruct t; simpl in E; congruence).
    subst t; rewrite (H c Hc eq_refl); destruct Hc as [-> | ->]; reflexivity.
  - destruct a as [t | f], b as [u | g]; simpl in *; auto.
Qed.

(** The environment under the motive's binder: the bound variable is
    the neutral [var 0], and the other values are renamed past it. *)
Lemma nbe_env_motive phi Gamma rho delta :
  nbe_env phi Gamma rho delta ->
  nbe_env phi (TBool :: Gamma) (econs vvar0 (fun n => vren S (rho n))) delta.
Proof.
  intros [[He Hg] Hn].
  assert (He' : erel (econs vvar0 (fun n => vren S (rho n)))
                  (econs vvar0 (fun n => vren S (rho n))))
    by (apply erel_econs; [apply vrel_var0 | apply erel_vren, He]).
  assert (HS : forall A sigma, rteq (rty_ren S (evalty A rho delta sigma))
    (evalty (ty_ren S A) (econs vvar0 (fun n => vren S (rho n))) delta sigma)).
  { intros A sigma; apply rteq_sym.
    eapply rteq_trans; [apply (evalty_ren A S _ delta He'), seq_refl |].
    apply (evalty_vren A S rho delta He), seq_refl. }
  split; [split; [exact He' |] |].
  - intros n A Hin sigma Hs; inversion Hin as [? ? | ? ? ? m Hm]; subst; [exact I |].
    rewrite shape_of_ren; eapply rtyped_rteq; [apply rtyped_ren, (Hg _ _ Hm _ Hs) | apply HS].
  - intros n A Hin sigma tau Hs; inversion Hin as [? ? | ? ? ? m Hm]; subst.
    + intros c [-> | ->] E; discriminate E.
    + rewrite shape_of_ren; apply rnat_ren, (Hn _ _ Hm _ tau Hs).
Qed.

(** A type read at a stage depends only on its environment's readings
    at later stages. *)
Lemma evalty_local A rho rho' delta sigma :
  erel rho rho -> erel rho' rho' ->
  (forall n k, req (rho n (dcomp k sigma)) (rho' n (dcomp k sigma))) ->
  rteq (evalty A rho delta sigma) (evalty A rho' delta sigma).
Proof.
  intros H H' E; eapply rteq_trans; [apply evalty_stage, H |].
  eapply rteq_trans; [| apply rteq_sym, evalty_stage, H'].
  apply evalty_ext; [| apply seq_refl | apply seq_refl].
  intros n k k' Hk; unfold venv, vshift.
  eapply req_trans; [apply E | apply H', dcomp_seq; [exact Hk | apply seq_refl]].
Qed.

(** * The rules *)

Lemma nbe_env_scrutinee phi Gamma u rho delta :
  nbe_env phi Gamma rho delta -> sem_tm phi delta u TBool rho ->
  nbe_env phi (TBool :: Gamma) (econs (eval u rho delta) rho) delta.
Proof.
  intros Hg [Tu Nu]; split.
  - apply nbe_good_econs; [apply Hg | apply eval_ext; [apply Hg | apply seq_refl] | exact Tu].
  - apply nbe_natural_econs; [apply Hg | exact Nu].
Qed.

Lemma fund_T_if phi Gamma C u v1 v2 :
  sem_wf_ty phi (TBool :: Gamma) C -> sem_has_ty phi Gamma u TBool ->
  sem_has_ty phi Gamma v1 (ty_subst1 ttrue C) -> sem_has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  sem_has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof.
  intros HC Hu H1 H2 rho delta Hg.
  pose proof (Hu _ _ Hg) as Su; destruct Su as [Tu Nu].
  destruct (HC _ _ (nbe_env_scrutinee _ _ _ _ _ Hg (Hu _ _ Hg))) as [WC NC].
  destruct (H1 _ _ Hg) as [T1 N1], (H2 _ _ Hg) as [T2 N2].
  split; [apply sem_if | apply nat_if]; try apply Hg; assumption.
Qed.

Lemma fund_E_if_true phi Gamma C v1 v2 :
  sem_has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
  sem_tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C).
Proof.
  intros H; apply sem_tm_eq_intro; [exact H | intros; exact (req_refl _)].
Qed.

Lemma fund_E_if_false phi Gamma C v1 v2 :
  sem_has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
  sem_tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C).
Proof.
  intros H; apply sem_tm_eq_intro; [exact H | intros; exact (req_refl _)].
Qed.

Lemma fund_E_if phi Gamma C C' u u' v1 v1' v2 v2' :
  sem_ty_eq phi (TBool :: Gamma) C C' -> sem_tm_eq phi Gamma u u' TBool ->
  sem_tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
  sem_tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
  sem_tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C).
Proof.
  intros HC Hu H1 H2; apply sem_tm_eq_intro.
  { apply fund_T_if; intros ? ? Hg;
      [apply (HC _ _ Hg) | apply (Hu _ _ Hg) | apply (H1 _ _ Hg) | apply (H2 _ _ Hg)]. }
  intros rho delta Hg sigma Hs; pose proof (proj1 (proj1 Hg)) as He.
  destruct (Hu _ _ Hg) as (Su & Su' & Eu).
  destruct (HC _ _ (nbe_env_scrutinee _ _ _ _ _ Hg Su)) as (WC & WC' & EC).
  pose proof (sem_ty_shape _ _ _ _ _ _ WC WC' Hs (EC _ Hs)) as SC.
  destruct (HC _ _ (nbe_env_motive _ _ _ _ Hg)) as (_ & _ & EM).
  rewrite !eval_if, <- SC.
  apply rif_req; [apply Eu, Hs | apply (H1 _ _ Hg), Hs | apply (H2 _ _ Hg), Hs |].
  intros e.
  rewrite (readback_ty_ext _ (tshift sigma (evalty C _ delta)) (tshift sigma (evalty C' _ delta)))
    by (intros k; apply EM, sat_refine, Hs).
  rewrite (readback_ext _ (vshift sigma (eval v1 rho delta)) (vshift sigma (eval v1' rho delta)))
    by (intros k; apply (H1 _ _ Hg), sat_refine, Hs).
  rewrite (readback_ext _ (vshift sigma (eval v2 rho delta)) (vshift sigma (eval v2' rho delta)))
    by (intros k; apply (H2 _ _ Hg), sat_refine, Hs).
  apply rreflect_rteq; eapply rteq_trans; [apply EC, Hs |].
  apply evalty_local; [apply erel_econs; [apply eval_ext; auto using seq_refl | exact He] ..|].
  intros [| n] k; [apply Eu, sat_refine, Hs | apply req_refl].
Qed.
