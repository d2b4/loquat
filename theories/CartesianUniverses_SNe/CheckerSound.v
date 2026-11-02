(** Soundness of C4-SNe's checker: a type it accepts is well formed, a
    type it infers for a term is a type of the term, and a term it
    accepts at a well-formed type has that type.

    Source: Written here, for the rules of [Typing.v], after
    CartesianPaths_SNe.CheckerSound (C1b-SNe), by induction on the fuel
    of Checker.v. The type of a path application's function is
    replaced by its normal form by soundness of normalization
    (Soundness.v).

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Checker,
    CartesianUniverses_SNe.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool PeanoNat.
From Loquat.CartesianUniverses_SNe Require Export Checker Presupposition.
Import ListNotations.

(** * Soundness *)

Lemma against_sound Gamma t o A :
  wf_ty Gamma A -> (forall T, o = Some T -> has_ty Gamma t T) ->
  against Gamma o A = true -> has_ty Gamma t A.
Proof.
  intros HA Ho; destruct o as [T |]; simpl; [| discriminate].
  pose proof (Ho T eq_refl) as Ht; intros E.
  apply (conv_ty_spec _ _ _ (has_ty_wf _ _ _ Ht) HA) in E.
  exact (T_conv _ _ _ _ Ht E).
Qed.

(** Destruct the condition of the first [if] in [H]. *)
Ltac case_if H E := match type of H with context [if ?c then _ else _] => destruct c eqn:E end.

Theorem checker_sound_k k :
  (forall Gamma A, wf_ctx Gamma -> check_ty_k k Gamma A = true -> wf_ty Gamma A) /\
  (forall Gamma t T, wf_ctx Gamma -> infer_k k Gamma t = Some T -> has_ty Gamma t T).
Proof.
  induction k as [| k [IHA IHt]]; [split; intros; discriminate |].
  assert (Uc : forall Gamma t A, wf_ctx Gamma -> wf_ty Gamma A ->
    against Gamma (infer_k k Gamma t) A = true -> has_ty Gamma t A)
    by (intros Gamma t A HG HA; apply against_sound; [exact HA | intros T; apply IHt, HG]).
  split.
  - intros Gamma A HG H; destruct A as [| | | A a0 a1 | | | l | a]; cbn [check_ty_k] in H;
      try discriminate.
    + now apply W_bool.
    + rewrite !andb_true_iff in H; destruct H as [[HA H0] H1].
      pose proof (IHA _ _ (wf_ctx_dshift _ HG) HA) as HA'.
      apply W_path; [exact HA' | exact (Uc _ _ _ HG (wf_ty_line _ _ _ HA') H0)
        | exact (Uc _ _ _ HG (wf_ty_line _ _ _ HA') H1)].
    + apply Nat.eqb_eq in H as ->; now apply W_U.
    + exact (W_El _ _ (Uc _ _ _ HG (W_U _ HG) H)).
  - intros Gamma t T HG H;
    destruct t as [n | | | C' u v1 v2 | | | | | | t | t r | | | | | | | | | | l | | | | a a0 a1 | |];
      cbn [infer_k] in H; try discriminate.
    + apply lookup_in_ctx in H; exact (T_var _ _ _ HG H).
    + injection H as <-; now apply T_true.
    + injection H as <-; now apply T_false.
    + destruct (unshift C') as [C |] eqn:EC; [apply unshift_spec in EC as -> | discriminate].
      case_if H E; [injection H as <- | discriminate].
      rewrite !andb_true_iff in E; destruct E as [[[HC Hu] H1] H2].
      pose proof (IHA _ _ HG HC) as HC'.
      exact (T_if _ _ _ _ _ HC' (Uc _ _ _ HG (W_bool _ HG) Hu)
        (Uc _ _ _ HG HC' H1) (Uc _ _ _ HG HC' H2)).
    + destruct (infer_k k _ t) as [A |] eqn:E; [injection H as <- | discriminate].
      pose proof (IHt _ _ _ (wf_ctx_dshift _ HG) E) as Ht.
      apply T_plam; [exact Ht | apply E_refl, has_ty_line_at, Ht ..].
    + destruct (infer_k k Gamma t) as [T0 |] eqn:E; [| discriminate].
      pose proof (IHt _ _ _ HG E) as Ht.
      pose proof (normty_sound _ _ (has_ty_wf _ _ _ Ht)) as HN.
      destruct (normty Gamma T0) as [| | | A x0 x1 | | | |]; try discriminate.
      injection H as <-; exact (T_papp _ _ _ _ _ _ (T_conv _ _ _ _ Ht HN)).
    + case_if H E; [injection H as <- | discriminate].
      apply Nat.eqb_eq in E as ->; now apply T_cbool.
    + case_if H E; [injection H as <- | discriminate].
      rewrite !andb_true_iff in E; destruct E as [[Ha H0] H1].
      pose proof (wf_ctx_dshift _ HG) as HG'.
      pose proof (Uc _ _ _ HG' (W_U _ HG') Ha) as Ha'.
      apply T_cpath; [exact Ha' | apply (Uc _ _ _ HG) ..]; [| exact H0 | | exact H1];
        apply W_El, (has_ty_line_at _ _ _ (TU 0)), Ha'.
Qed.

Corollary check_ty_sound Gamma A : wf_ctx Gamma -> check_ty Gamma A = true -> wf_ty Gamma A.
Proof. apply checker_sound_k. Qed.

Corollary infer_sound Gamma t A :
  wf_ctx Gamma -> infer Gamma t = Some A -> has_ty Gamma t A /\ wf_ty Gamma A.
Proof.
  intros HG E; pose proof (proj2 (checker_sound_k _) _ _ _ HG E) as Ht.
  exact (conj Ht (has_ty_wf _ _ _ Ht)).
Qed.

Corollary check_sound Gamma t A :
  wf_ctx Gamma -> wf_ty Gamma A -> check Gamma t A = true -> has_ty Gamma t A.
Proof.
  unfold check; intros HG HA; apply against_sound; [exact HA |].
  intros T; apply (proj2 (checker_sound_k _)), HG.
Qed.
