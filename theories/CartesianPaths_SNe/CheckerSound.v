(** Soundness of C1b-SNe's checker: a type it accepts is well formed,
    and a term it accepts is typed at the type it returns, which is
    well formed.

    Source: Written here, for the rules of [Typing.v], after
    CartesianPaths.CheckerSound (C1b) without cofibrations, by
    induction on the fuel of Checker.v.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.Checker, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPaths_SNe Require Export Checker.
Import ListNotations.

(** * Well-formed types *)

Lemma in_ctx_wf Gamma n A : wf_ctx Gamma -> in_ctx Gamma n A -> wf_ty Gamma A.
Proof.
  intros HG Hn; revert HG; induction Hn; intros HG; inversion HG; subst;
    apply wf_ty_weaken; auto.
Qed.

Lemma wf_path_inv Gamma A a0 a1 :
  wf_ty Gamma (TPath A a0 a1) ->
  wf_ty (dshift_ctx Gamma) A /\ has_ty Gamma a0 (ty_dsubst1 d0 A) /\
  has_ty Gamma a1 (ty_dsubst1 d1 A).
Proof. intros H; inversion H; subst; auto. Qed.

Corollary wf_ty_dsubst1 Gamma A r :
  wf_ty (dshift_ctx Gamma) A -> wf_ty Gamma (ty_dsubst1 r A).
Proof.
  intros H; rewrite <- (dshift_ctx_dsubst1 r Gamma); exact (wf_ty_dsubst _ _ _ H).
Qed.

(** * Soundness *)

Definition mode_ok Gamma (mode : option ty) : Prop :=
  match mode with
  | Some A => wf_ty Gamma A
  | None => True
  end.

Definition tc_ok Gamma t (mode : option ty) T : Prop :=
  has_ty Gamma t T /\ wf_ty Gamma T /\ (forall A, mode = Some A -> T = A).

Lemma finish_sound Gamma t T mode T' :
  has_ty Gamma t T -> wf_ty Gamma T -> mode_ok Gamma mode ->
  finish Gamma T mode = Some T' -> tc_ok Gamma t mode T'.
Proof.
  intros Ht HT Hm; destruct mode as [A |]; simpl.
  - destruct (conv_ty Gamma T A) eqn:E; intros H; [injection H as <- | discriminate].
    apply (conv_ty_spec _ _ _ HT Hm) in E.
    repeat split; [exact (T_conv _ _ _ _ Ht E) | exact Hm | congruence].
  - intros H; injection H as <-; repeat split; [exact Ht | exact HT | discriminate].
Qed.

(** Destruct the condition of the first [if] in [H]. *)
Ltac case_if H E := match type of H with context [if ?c then _ else _] => destruct c eqn:E end.

Theorem checker_sound_k k :
  (forall Gamma A, wf_ctx Gamma -> check_ty_k k Gamma A = true -> wf_ty Gamma A) /\
  (forall Gamma t mode T, wf_ctx Gamma -> mode_ok Gamma mode ->
     tc_k k Gamma t mode = Some T -> tc_ok Gamma t mode T).
Proof.
  induction k as [| k [IHA IHt]]; [split; intros; discriminate |].
  assert (Uc : forall Gamma t A, wf_ctx Gamma -> wf_ty Gamma A ->
    ok (tc_k k Gamma t (Some A)) = true -> has_ty Gamma t A).
  { intros Gamma t A HG HA H; destruct (tc_k k Gamma t (Some A)) as [T |] eqn:E; [| discriminate].
    destruct (IHt _ _ (Some A) _ HG HA E) as (Ht & _ & HT); now rewrite <- (HT A eq_refl). }
  split.
  - intros Gamma [| A a0 a1] HG H; cbn [check_ty_k] in H; [now apply W_bool |].
    rewrite !andb_true_iff in H; destruct H as [[HA H0] H1].
    pose proof (IHA _ _ (wf_ctx_dshift _ HG) HA) as HA'.
    apply W_path; [exact HA' | exact (Uc _ _ _ HG (wf_ty_dsubst1 _ _ _ HA') H0)
      | exact (Uc _ _ _ HG (wf_ty_dsubst1 _ _ _ HA') H1)].
  - intros Gamma t mode T HG Hm H; destruct t as [n | | | C' u v1 v2 | t | t r | | |];
      cbn [tc_k] in H; try discriminate.
    + destruct (lookup Gamma n) as [T0 |] eqn:E; [| discriminate].
      apply lookup_in_ctx in E.
      exact (finish_sound _ _ _ _ _ (T_var _ _ _ HG E) (in_ctx_wf _ _ _ HG E) Hm H).
    + exact (finish_sound _ _ _ _ _ (T_true _ HG) (W_bool _ HG) Hm H).
    + exact (finish_sound _ _ _ _ _ (T_false _ HG) (W_bool _ HG) Hm H).
    + destruct (unshift C') as [C |] eqn:EC; [apply unshift_spec in EC as -> | discriminate].
      case_if H E; [| discriminate].
      rewrite !andb_true_iff in E; destruct E as [[[HC Hu] H1] H2].
      pose proof (IHA _ _ HG HC) as HC'.
      exact (finish_sound _ _ _ _ _ (T_if _ _ _ _ _ HC' (Uc _ _ _ HG (W_bool _ HG) Hu)
        (Uc _ _ _ HG HC' H1) (Uc _ _ _ HG HC' H2)) HC' Hm H).
    + pose proof (wf_ctx_dshift _ HG) as HG'.
      destruct mode as [[| A a0 a1] |]; [discriminate | |].
      * case_if H E; [injection H as <- | discriminate].
        rewrite !andb_true_iff in E; destruct E as [[Ht H0] H1].
        pose proof Hm as (HA & Ha0 & Ha1)%wf_path_inv.
        pose proof (Uc _ _ _ HG' HA Ht) as Ht'.
        apply conv_tm_spec in H0; [| exact (has_ty_dsubst1 _ _ _ _ Ht') | exact Ha0].
        apply conv_tm_spec in H1; [| exact (has_ty_dsubst1 _ _ _ _ Ht') | exact Ha1].
        repeat split; [now apply T_plam | exact Hm | congruence].
      * destruct (tc_k k _ t None) as [A |] eqn:E; [injection H as <- | discriminate].
        destruct (IHt _ _ None _ HG' I E) as (Ht' & HA & _).
        pose proof (has_ty_dsubst1 _ _ _ d0 Ht') as H0.
        pose proof (has_ty_dsubst1 _ _ _ d1 Ht') as H1.
        repeat split; [apply T_plam; [exact Ht' | apply E_refl, H0 | apply E_refl, H1]
          | apply W_path; [exact HA | exact H0 | exact H1] | discriminate].
    + destruct (tc_k k Gamma t None) as [[| A x0 x1] |] eqn:E; try discriminate.
      destruct (IHt _ _ None _ HG I E) as (Ht & (HA & _ & _)%wf_path_inv & _).
      exact (finish_sound _ _ _ _ _ (T_papp _ _ _ _ _ _ Ht) (wf_ty_dsubst1 _ _ _ HA) Hm H).
Qed.

Corollary check_ty_sound Gamma A : wf_ctx Gamma -> check_ty Gamma A = true -> wf_ty Gamma A.
Proof. apply checker_sound_k. Qed.

Corollary check_sound Gamma t A :
  wf_ctx Gamma -> wf_ty Gamma A -> check Gamma t A = true -> has_ty Gamma t A.
Proof.
  unfold check; intros HG HA H.
  destruct (tc_k _ Gamma t (Some A)) as [T |] eqn:E; [| discriminate].
  destruct (proj2 (checker_sound_k _) _ _ (Some A) _ HG HA E) as (Ht & _ & HT).
  now rewrite <- (HT A eq_refl).
Qed.

Corollary infer_sound Gamma t A :
  wf_ctx Gamma -> infer Gamma t = Some A -> has_ty Gamma t A /\ wf_ty Gamma A.
Proof. intros HG E; destruct (proj2 (checker_sound_k _) _ _ None _ HG I E) as (? & ? & _); auto. Qed.
