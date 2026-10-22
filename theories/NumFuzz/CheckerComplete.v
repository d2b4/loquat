(** Completeness of NumFuzz's checker: synthesis succeeds on every
    annotated term that has a type, and the type and the vector are in
    what it returns. With soundness (NumFuzz.CheckerSound), checking
    at a type and a vector decides the annotated typing.

    Source: Written here, for the checker of NumFuzz.Checker; Kellison
    and Hsu (Numerical Fuzz: A Type System for Rounding Error Analysis,
    arXiv 2405.04612v2, Theorem 6.3, p. 27) prove only their
    algorithm's soundness, and the annotations and strict bounds of
    the owner decision of 2026-10-21 (docs/process/backlog.md) make
    this checker complete for the annotated typing.

    System: NumFuzz. Layer: algorithms.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, NumFuzz.Bounds,
    NumFuzz.ScaledBounds, NumFuzz.Annotated, NumFuzz.BoundedTypes,
    NumFuzz.BoundedTypesComplete, NumFuzz.BoundVectors,
    NumFuzz.Checker, NumFuzz.CheckerSound, Fuzz.Grade, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Arith Lia.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Syntax Typing Bounds ScaledBounds
  Annotated BoundedTypes BoundedTypesComplete BoundVectors Checker
  CheckerSound.
Import ListNotations.

Section Completeness.

Context {R Ops : Type}.
Variable op_ty : Ops -> ty.
Variable eps : grade.

Local Notation atyped := (@atyped R Ops op_ty eps).
Local Notation synth := (@synth R Ops op_ty eps).
Local Notation check := (@check R Ops op_ty eps).

(** * Synthesis *)

Lemma synth_ok a : forall G B u, synth G a = Some (B, u) -> bok B.
Proof.
  induction a; intros G B u E; cbn [Checker.synth] in E;
    repeat match goal with
    | E : None = Some _ |- _ => discriminate E
    | E : Some (_, _) = Some _ |- _ => injection E as <- <-
    | E : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:?
    | E : match ?c with _ => _ end = Some _ |- _ =>
        let H := fresh "E" in
        first [destruct c as [[? ?]|] eqn:H | destruct c eqn:H]
    end; cbn; eauto using bok_blift, arr_of_ok, bok_bmeet;
    match goal with
    | E : with_of _ = Some _ |- _ => destruct (with_of_ok _ _ _ E); eauto
    end.
Qed.

(** Rewrite a match of [synth] with what is known of its scrutinee. *)
Local Ltac reduce_synth :=
  repeat match goal with
  | H : value (erase ?v) |- context [is_value (erase ?v)] =>
      rewrite (proj2 (is_value_spec _) H)
  | E : Checker.synth _ _ ?G ?a = Some _ |- context [Checker.synth _ _ ?G ?a] =>
      rewrite E
  | E : arr_of ?B = Some _ |- context [arr_of ?B] => rewrite E
  | E : with_of ?B = Some _ |- context [with_of ?B] => rewrite E
  | E : mon_of ?B = Some _ |- context [mon_of ?B] => rewrite E
  | E : bang_of ?B = Some _ |- context [bang_of ?B] => rewrite E
  | E : bmeet ?B ?C = Some _ |- context [bmeet ?B ?C] => rewrite E
  | E : bdiv ?B ?C = Some _ |- context [bdiv ?B ?C] => rewrite E
  | E : nth_error ?G ?x = Some _ |- context [nth_error ?G ?x] => rewrite E
  | H : bin ?A ?B |- context [bin_dec ?A ?B] =>
      destruct (bin_dec A B) as [_|n]; [|contradiction]
  | H : sat ?r ?b |- context [sat_dec ?r ?b] =>
      destruct (sat_dec r b) as [_|n]; [|contradiction]
  end; cbn [andb]; do 2 eexists; split; [reflexivity|].

Theorem synth_complete G g a T : atyped G g a T ->
  exists B u, synth G a = Some (B, u) /\ bin T B /\ vsat (length G) g u.
Proof.
  induction 1;
    repeat match goal with
    | IH : exists B u, synth _ _ = Some (B, u) /\ _ |- _ =>
        let B := fresh "B" in let u := fresh "u" in
        let E := fresh "E" in let HB := fresh "HB" in let Hu := fresh "Hu" in
        destruct IH as (B & u & E & HB & Hu)
    end; cbn [Checker.synth].
  - (* A_var *)
    reduce_synth. split; [apply bin_blift|].
    intros y Hy. unfold bvar. destruct (Nat.eqb_spec y x); subst;
      [exact H0 | apply le_zero].
  - do 2 eexists. split; [reflexivity|].
    split; [reflexivity | intros y _; apply le_zero].
  - do 2 eexists. split; [reflexivity|].
    split; [reflexivity | intros y _; apply le_zero].
  - (* A_lam *)
    assert (H0 : sat gone (u0 0)) by (apply (Hu 0); cbn; lia).
    reduce_synth. split; [split; auto|].
    intros y Hy. apply (Hu (S y)). cbn. lia.
  - (* A_app *)
    destruct (arr_of_complete _ _ _ HB0) as (C & EC & HC).
    reduce_synth. split; [exact HC|].
    intros y Hy. apply sat_badd. exists (g y), (d y).
    split; [apply Hu0, Hy|]. split; [apply Hu, Hy | apply le_refl].
  - (* A_wpair *)
    reduce_synth. split; [split; assumption|].
    intros y Hy. apply sat_bmax. split; [apply Hu0, Hy | apply Hu, Hy].
  - destruct (with_of_complete _ _ _ HB) as (B1 & B2 & EW & H1 & H2).
    reduce_synth. split; [exact H1 | exact Hu].
  - destruct (with_of_complete _ _ _ HB) as (B1 & B2 & EW & H1 & H2).
    reduce_synth. split; [exact H2 | exact Hu].
  - (* A_tpair *)
    reduce_synth. split; [split; assumption|].
    intros y Hy. apply sat_badd. exists (g y), (d y).
    split; [apply Hu0, Hy|]. split; [apply Hu, Hy | apply le_refl].
  - (* A_letpair *)
    reduce_synth. split; [exact HB|].
    intros y Hy. apply sat_scaled;
      [apply sat_bmax; split; [apply (Hu 0) | apply (Hu 1)]; cbn; lia
      | apply Hu0, Hy | apply (Hu (S (S y))); cbn; lia].
  - reduce_synth. split; [split; [assumption | reflexivity] | exact Hu].
  - reduce_synth. split; [split; [reflexivity | assumption] | exact Hu].
  - (* A_case *)
    destruct (bmeet_complete _ _ _ HB0 HB) as (C' & EC & HC).
    reduce_synth. split; [exact HC|].
    intros y Hy. apply sat_scaled.
    + unfold bpos. apply sat_bmax. split; [|apply sat_pos, H0].
      apply sat_bmax. split; [apply (Hu0 0) | apply (Hu 0)]; cbn; lia.
    + apply Hu1, Hy.
    + apply sat_bmax.
      split; [apply (Hu0 (S y)) | apply (Hu (S y))]; cbn; lia.
  - (* A_box *)
    reduce_synth. split; [split; [reflexivity | assumption]|].
    intros y Hy. apply sat_bmul. exists s, (g y).
    split; [apply le_refl|]. split; [apply Hu, Hy | apply le_refl].
  - (* A_letbox *)
    pose proof (bang_of_complete _ _ _ HB0) as EB.
    assert (Ht : sat (gmul t s) (u0 0)) by (apply (Hu 0); cbn; lia).
    destruct (bdiv (u0 0) s) as [c|] eqn:Ed;
      [|exfalso; exact (bdiv_none _ _ Ed t Ht)].
    apply (bdiv_some _ _ _ Ed) in Ht.
    reduce_synth. split; [exact HB|].
    intros y Hy. apply sat_scaled; [exact Ht | apply Hu0, Hy |].
    apply (Hu (S y)). cbn. lia.
  - (* A_let *)
    reduce_synth. split; [exact HB|].
    intros y Hy.
    apply sat_scaled; [| apply Hu0, Hy | apply (Hu (S y)); cbn; lia].
    unfold bpos. apply sat_bmax. split; [|apply sat_pos; assumption].
    apply (Hu 0). cbn. lia.
  - (* A_sub: the types synthesized are closed under it *)
    do 2 eexists. split; [exact E|]. split; [|exact Hu].
    exact (bok_up _ _ _ _ (synth_ok _ _ _ _ E) HB H0).
  - reduce_synth.
    split; [split; [apply le_refl | assumption] | exact Hu].
  - reduce_synth.
    split; [split; [apply le_refl | reflexivity] | exact Hu].
  - (* A_bind *)
    destruct (mon_of_complete _ _ _ HB0) as (br & BA & Er & Hr & HA).
    destruct (mon_of_complete _ _ _ HB) as (bq & BB & Eq & Hq & HBB).
    assert (Hs : sat s (u0 0)) by (apply (Hu 0); cbn; lia).
    reduce_synth.
    split; [split; [apply sat_scaled; assumption | exact HBB]|].
    intros y Hy. apply sat_scaled; [exact Hs | apply Hu0, Hy |].
    apply (Hu (S y)). cbn. lia.
  - reduce_synth. split; [reflexivity | exact Hu].
  - (* A_weak *)
    do 2 eexists. split; [exact E|]. split; [exact HB|].
    intros y Hy. eapply sat_mono; [apply Hu, Hy | apply H0].
Qed.

(** * Deciding the annotated typing *)

Theorem check_complete G g a A : atyped G g a A -> check G g a A = true.
Proof.
  intros H. destruct (synth_complete G g a A H) as (B & u & E & HB & Hu).
  unfold Checker.check. rewrite E.
  destruct (bin_dec A B) as [_|n]; [|contradiction].
  apply forallb_forall. intros x Hx. apply in_seq in Hx.
  destruct (sat_dec (g x) (u x)) as [_|n]; [reflexivity|].
  exfalso. apply n, Hu. lia.
Qed.

Theorem check_correct G g a A : check G g a A = true <-> atyped G g a A.
Proof. split; [apply check_sound | apply check_complete]. Qed.

Definition check_dec G g a A : {atyped G g a A} + {~ atyped G g a A}.
Proof.
  destruct (check G g a A) eqn:E.
  - left. apply check_sound, E.
  - right. intros H. apply check_complete in H. congruence.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** No derivation gives [let y = x in ()] sensitivity 0 to [x]. *)
Example let_untyped_at_zero :
  ~ atyped [TNum] vzero (aletin TNum (avar 0) aunit) TUnit.
Proof. intros H. apply check_complete in H. discriminate H. Qed.

End Completeness.
