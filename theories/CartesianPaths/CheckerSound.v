(** Soundness of C1b's type checker (Checker.v): a type it accepts is
    well formed, and a term it types has that type, which is well
    formed and is the expected one in checking mode.

    Source: Written here, for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. By mutual induction on types and terms; equations are
    sound by FaceDecision.v, a glued type by SplitCheck.v, and a term
    typed only under [0 = 1] by Inversion.v's [has_ty_absurd].

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Checker, CartesianPaths.Normalization,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export Checker.
From Loquat.CartesianPaths Require Import Normalization.
Import ListNotations.

(** * Soundness *)

Definition mode_ok phi Gamma (mode : option ty) : Prop :=
  match mode with
  | Some A => wf_ty phi Gamma A
  | None => True
  end.

Definition tc_ok phi Gamma t (mode : option ty) T : Prop :=
  has_ty phi Gamma t T /\ wf_ty phi Gamma T /\ (forall A, mode = Some A -> T = A).

Definition tc_sound t : Prop :=
  forall phi Gamma mode T, wf_ctx phi Gamma -> mode_ok phi Gamma mode ->
  tc phi Gamma t mode = Some T -> tc_ok phi Gamma t mode T.

Lemma finish_sound phi Gamma t T mode T' :
  has_ty phi Gamma t T -> wf_ty phi Gamma T -> mode_ok phi Gamma mode ->
  finish phi Gamma T mode = Some T' -> tc_ok phi Gamma t mode T'.
Proof.
  intros Ht HT Hm; destruct mode as [A |]; simpl.
  - destruct (conv_ty phi Gamma T A) eqn:E; intros H; [injection H as <- | discriminate].
    apply (conv_ty_spec _ _ _ _ HT Hm) in E.
    repeat split; [exact (T_conv _ _ _ _ _ Ht E) | exact Hm | congruence].
  - intros H; injection H as <-; repeat split; [exact Ht | exact HT | discriminate].
Qed.

Lemma use_check t phi Gamma A :
  tc_sound t -> wf_ctx phi Gamma -> wf_ty phi Gamma A ->
  ok (tc phi Gamma t (Some A)) = true -> has_ty phi Gamma t A.
Proof.
  intros IH HG HA H; destruct (tc phi Gamma t (Some A)) as [T |] eqn:E; [| discriminate].
  destruct (IH _ _ (Some A) _ HG HA E) as (Ht & _ & HT); now rewrite <- (HT A eq_refl).
Qed.

Lemma use_infer t phi Gamma T :
  tc_sound t -> wf_ctx phi Gamma -> tc phi Gamma t None = Some T ->
  has_ty phi Gamma t T /\ wf_ty phi Gamma T.
Proof. intros IH HG E; destruct (IH _ _ None _ HG I E) as (Ht & HT & _); now split. Qed.

(** Destruct the condition of the first [if] in [H]. *)
Ltac case_if H E := match type of H with context [if ?c then _ else _] => destruct c eqn:E end.

Lemma has_ty_cof_mid phi Gamma a b u A :
  has_ty (b :: phi) Gamma u A -> has_ty (b :: a :: phi) Gamma u A.
Proof. intros H; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H _ (cof_le_mid _ _ _)). Qed.

Theorem checker_sound :
  (forall A phi Gamma, wf_ctx phi Gamma -> check_ty phi Gamma A = true -> wf_ty phi Gamma A) /\
  (forall t, tc_sound t).
Proof.
  apply ty_tm_mut.
  - intros phi Gamma HG _; now apply W_bool.
  - intros A IHA a0 IH0 a1 IH1 phi Gamma HG H; cbn [check_ty] in H.
    rewrite !andb_true_iff in H; destruct H as [[HA H0] H1].
    pose proof (IHA _ _ (wf_ctx_dshift _ _ HG) HA) as HA'.
    apply W_path; [exact HA' | exact (use_check _ _ _ _ IH0 HG (wf_ty_dsubst1 _ _ _ _ HA') H0)
      | exact (use_check _ _ _ _ IH1 HG (wf_ty_dsubst1 _ _ _ _ HA') H1)].
  - intros n phi Gamma mode T HG Hm H; cbn [tc] in H.
    destruct (lookup Gamma n) as [T0 |] eqn:E; [| discriminate].
    apply lookup_in_ctx in E.
    exact (finish_sound _ _ _ _ _ _ (T_var _ _ _ _ HG E) (in_ctx_wf _ _ _ _ HG E) Hm H).
  - intros phi Gamma mode T HG Hm H; cbn [tc] in H.
    exact (finish_sound _ _ _ _ _ _ (T_true _ _ HG) (W_bool _ _ HG) Hm H).
  - intros phi Gamma mode T HG Hm H; cbn [tc] in H.
    exact (finish_sound _ _ _ _ _ _ (T_false _ _ HG) (W_bool _ _ HG) Hm H).
  - intros C IHC u IHu v1 IH1 v2 IH2 phi Gamma mode T HG Hm H; cbn [tc] in H.
    case_if H E; [| discriminate].
    rewrite !andb_true_iff in E; destruct E as [[[HC Hu] H1] H2].
    pose proof (IHC _ _ (wf_ctx_cons_bool _ _ HG) HC) as HC'.
    pose proof (use_check _ _ _ _ IHu HG (W_bool _ _ HG) Hu) as Hu'.
    pose proof (use_check _ _ _ _ IH1 HG (wf_ty_subst1 _ _ _ _ HC' (T_true _ _ HG)) H1) as H1'.
    pose proof (use_check _ _ _ _ IH2 HG (wf_ty_subst1 _ _ _ _ HC' (T_false _ _ HG)) H2) as H2'.
    exact (finish_sound _ _ _ _ _ _ (T_if _ _ _ _ _ _ HC' Hu' H1' H2')
      (wf_ty_subst1 _ _ _ _ HC' Hu') Hm H).
  - intros t IHt phi Gamma mode T HG Hm H; cbn [tc] in H.
    pose proof (wf_ctx_dshift _ _ HG) as HG'.
    destruct mode as [[| A a0 a1] |].
    + case_if H E; [injection H as <- | discriminate].
      rewrite andb_true_iff in E; destruct E as [Hbot Ht]; apply decide_sound in Hbot.
      pose proof (use_check _ _ _ _ IHt HG' (W_bool _ _ HG') Ht) as Ht'.
      repeat split; [| exact Hm | congruence].
      apply (has_ty_absurd _ _ _ (TPath TBool (tm_dsubst1 d0 t) (tm_dsubst1 d1 t)));
        [exact Hbot | | exact Hm].
      apply T_plam; [exact Ht' | apply E_refl, (has_ty_dsubst1 _ _ _ _ d0 Ht')
        | apply E_refl, (has_ty_dsubst1 _ _ _ _ d1 Ht')].
    + case_if H E; [injection H as <- | discriminate].
      rewrite !andb_true_iff in E; destruct E as [[Ht H0] H1].
      pose proof Hm as (HA & Ha0 & Ha1)%wf_path_inv.
      pose proof (use_check _ _ _ _ IHt HG' HA Ht) as Ht'.
      apply conv_tm_spec in H0;
        [| exact (wf_ty_dsubst1 _ _ _ _ HA) | exact (has_ty_dsubst1 _ _ _ _ _ Ht') | exact Ha0].
      apply conv_tm_spec in H1;
        [| exact (wf_ty_dsubst1 _ _ _ _ HA) | exact (has_ty_dsubst1 _ _ _ _ _ Ht') | exact Ha1].
      repeat split; [now apply T_plam | exact Hm | congruence].
    + destruct (tc _ _ t None) as [A |] eqn:E; [injection H as <- | discriminate].
      destruct (use_infer _ _ _ _ IHt HG' E) as [Ht' HA].
      pose proof (has_ty_dsubst1 _ _ _ _ d0 Ht') as H0.
      pose proof (has_ty_dsubst1 _ _ _ _ d1 Ht') as H1.
      repeat split; [apply T_plam; [exact Ht' | apply E_refl, H0 | apply E_refl, H1]
        | apply W_path; [exact HA | exact H0 | exact H1] | discriminate].
  - intros t IHt r phi Gamma mode T HG Hm H; cbn [tc] in H.
    destruct (tc phi Gamma t None) as [[| A x0 x1] |] eqn:E; [| | discriminate].
    + case_if H Hbot; [apply decide_sound in Hbot | discriminate].
      destruct (use_infer _ _ _ _ IHt HG E) as [Ht _].
      assert (Hp : has_ty phi Gamma (papp t r) TBool)
        by exact (T_papp _ _ TBool ttrue ttrue t r
          (has_ty_absurd _ _ _ _ _ Hbot Ht (wf_ty_path_bool _ _ HG))).
      exact (finish_sound _ _ _ _ _ _ Hp (W_bool _ _ HG) Hm H).
    + destruct (use_infer _ _ _ _ IHt HG E) as [Ht (HA & _ & _)%wf_path_inv].
      exact (finish_sound _ _ _ _ _ _ (T_papp _ _ _ _ _ _ _ Ht) (wf_ty_dsubst1 _ _ _ _ HA) Hm H).
  - intros A IHA r r' a t IHt b IHb phi Gamma mode T HG Hm H; cbn [tc] in H.
    case_if H E; [| discriminate].
    rewrite !andb_true_iff in E; destruct E as [[[HA Ht] Hb] Hc].
    pose proof (IHA _ _ (wf_ctx_dshift _ _ HG) HA) as HA'.
    pose proof (use_check _ _ _ _ IHt (wf_ctx_cof_weaken _ _ _ (wf_ctx_dshift _ _ HG))
      (wf_ty_cof_cons _ _ _ _ HA') Ht) as Ht'.
    pose proof (use_check _ _ _ _ IHb HG (wf_ty_dsubst1 _ _ _ r HA') Hb) as Hb'.
    apply conv_tm_spec in Hc; [| exact (wf_ty_cof_cons _ _ _ _ (wf_ty_dsubst1 _ _ _ r HA'))
      | exact (has_ty_dsubst1 (a :: phi) _ _ _ r Ht') | exact (has_ty_cof_weaken _ _ _ _ _ Hb')].
    exact (finish_sound _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ (conj HA' (conj Ht' (conj Hb' Hc))))
      (wf_ty_dsubst1 _ _ _ r' HA') Hm H).
  - intros phi Gamma mode T HG Hm H; cbn [tc] in H.
    case_if H Hbot; [apply decide_sound in Hbot | discriminate].
    destruct mode as [A |]; injection H as <-.
    + repeat split; [now apply T_abort | exact Hm | congruence].
    + repeat split; [apply T_abort; [exact Hbot | apply W_bool, HG] | apply W_bool, HG
        | discriminate].
  - intros a t IHt b u IHu phi Gamma mode T HG Hm H; cbn [tc] in H.
    case_if H Hab; [apply decide_sound in Hab | discriminate].
    pose proof (wf_ctx_cof_weaken _ a _ HG) as HGa.
    pose proof (wf_ctx_cof_weaken _ b _ HG) as HGb.
    destruct mode as [A |].
    + case_if H E; [injection H as <- | discriminate].
      rewrite !andb_true_iff in E; destruct E as [[Ht Hu] Hc].
      pose proof (use_check _ _ _ _ IHt HGa (wf_ty_cof_cons _ _ _ _ Hm) Ht) as Ht'.
      pose proof (use_check _ _ _ _ IHu HGb (wf_ty_cof_cons _ _ _ _ Hm) Hu) as Hu'.
      apply conv_tm_spec in Hc; [| now apply wf_ty_cof_cons, wf_ty_cof_cons
        | now apply has_ty_cof_weaken | exact (has_ty_cof_mid _ _ _ _ _ _ Hu')].
      repeat split; [now apply T_split | exact Hm | congruence].
    + destruct (tc (a :: phi) Gamma t None) as [T1 |] eqn:E1; [| discriminate].
      destruct (tc (b :: phi) Gamma u None) as [T2 |] eqn:E2; [| discriminate].
      case_if H E; [injection H as <- | discriminate].
      rewrite andb_true_iff in E; destruct E as [Hs Hc].
      destruct (use_infer _ _ _ _ IHt HGa E1) as [Ht HT1].
      destruct (use_infer _ _ _ _ IHu HGb E2) as [Hu HT2].
      destruct (split_check_sound _ _ _ _ _ _ Hab HG HT1 HT2 Hs) as (HT & HTa & HTb).
      pose proof (T_conv _ _ _ _ _ Ht (TE_sym _ _ _ _ HTa)) as Ht'.
      pose proof (T_conv _ _ _ _ _ Hu (TE_sym _ _ _ _ HTb)) as Hu'.
      apply conv_tm_spec in Hc; [| now apply wf_ty_cof_cons, wf_ty_cof_cons
        | now apply has_ty_cof_weaken | exact (has_ty_cof_mid _ _ _ _ _ _ Hu')].
      repeat split; [now apply T_split | exact HT | discriminate].
Qed.
