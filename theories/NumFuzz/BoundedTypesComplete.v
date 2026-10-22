(** Completeness of the bounded types of NumFuzz.BoundedTypes, for
    NumFuzz's checker: a type in a bounded type has the shape an
    eliminator reads from it, and a type in two bounded types is in
    their meet. A bounded type that synthesis returns is closed under
    [T_sub], as the types of a term are: no exact monad stands where
    [T_sub] or a projection would read it ([bok]).

    Source: Written here, for the strict lower bounds of the owner
    decision of 2026-10-21 (docs/process/backlog.md), as
    NumFuzz.BoundedTypes.

    System: NumFuzz. Layer: algorithms.
    Dependencies: NumFuzz.Syntax, NumFuzz.Bounds, NumFuzz.BoundedTypes,
    Fuzz.Grade, Fuzz.Checker, Stdlib.

    License: MIT. *)

From Loquat.Fuzz Require Import Grade.
From Loquat.Fuzz Require Checker.
From Loquat.NumFuzz Require Import Syntax Bounds BoundedTypes.

(** * Closure under [T_sub] *)

(** The types of a term are closed under [T_sub], so no bounded type
    that synthesis returns is an exact monad, nor has one where a
    projection reads it. *)
Fixpoint bok (B : bty) : Prop :=
  match B with
  | bexact (TMon _ _) => False
  | bwith B1 B2 => bok B1 /\ bok B2
  | barr _ C => bok C
  | _ => True
  end.

Lemma bok_blift A : bok (blift A).
Proof. destruct A; cbn; auto. Qed.

Lemma bok_up B q r A : bok B -> bin (TMon q A) B -> gle q r ->
  bin (TMon r A) B.
Proof.
  destruct B as [[]| | | | | |]; cbn; intros Hok H Hl; try contradiction;
    try discriminate.
  destruct H as [H1 H2]. split; [eapply sat_mono; eassumption | exact H2].
Qed.

Lemma bmeet_complete B1 : forall B2 T, bin T B1 -> bin T B2 ->
  exists B, bmeet B1 B2 = Some B /\ bin T B.
Proof.
  induction B1 as [A | C1 IH1 C2 IH2 | C1 IH1 C2 IH2 | C1 IH1 C2 IH2
    | A C IH | s C IH | b C IH];
    intros [A'|D1 D2|D1 D2|D1 D2|A' D|s' D|b' D] T H1 H2; cbn [bmeet];
    repeat match goal with
    | H : bin ?T (bexact _) |- _ => cbn in H; subst T
    end;
    try match goal with
    | |- context [bin_dec ?A ?B] => destruct (bin_dec A B) as [|n];
      [eexists; split; reflexivity
      | exfalso; apply n; cbn; first [reflexivity | assumption]]
    end.
  all: destruct T; cbn in H1, H2; try contradiction;
    destruct H1 as [H1 H1'], H2 as [H2 H2']; subst;
    repeat match goal with
    | IH : forall B2 T, bin T ?C -> _, H : bin ?T ?C, H' : bin ?T ?D |- _ =>
        destruct (IH D T H H') as (? & -> & ?); clear H H'
    | |- context [ty_eq_dec ?A ?A] => destruct (ty_eq_dec A A); [|congruence]
    | |- context [Loquat.Fuzz.Checker.grade_eq_dec ?A ?A] =>
        destruct (Loquat.Fuzz.Checker.grade_eq_dec A A); [|congruence]
    end; cbn; eexists; (split; [reflexivity|]); cbn; auto.
  split; [apply sat_bmax|]; auto.
Qed.

Lemma bok_bmeet B1 : forall B2 B, bmeet B1 B2 = Some B ->
  bok B1 -> bok B2 -> bok B.
Proof.
  induction B1 as [A | C1 IH1 C2 IH2 | C1 IH1 C2 IH2 | C1 IH1 C2 IH2
    | A C IH | s C IH | b C IH];
    intros [A'|D1 D2|D1 D2|D1 D2|A' D|s' D|b' D] B E H1 H2; cbn in E;
    repeat match goal with
    | E : None = Some _ |- _ => discriminate E
    | E : Some _ = Some _ |- _ => injection E as <-
    | E : (if ?c then _ else _) = Some _ |- _ => destruct c
    | E : match ?c with _ => _ end = Some _ |- _ => destruct c eqn:?
    | E : option_map _ ?c = Some _ |- _ => destruct c eqn:?; cbn in E
    end; cbn in *; try tauto; eauto.
  destruct H1, H2. split; eauto.
Qed.

Lemma arr_of_complete B A T : bin (TArr A T) B ->
  exists C, arr_of B = Some (A, C) /\ bin T C.
Proof.
  destruct B as [[]| | | | | |]; cbn; intros H; try contradiction;
    try discriminate.
  - injection H as -> ->. eauto using bin_blift.
  - destruct H as [-> H]. eauto.
Qed.

Lemma arr_of_ok B A C : arr_of B = Some (A, C) -> bok B -> bok C.
Proof.
  destruct B as [[]| | | | | |]; cbn; intros E; try discriminate;
    injection E as <- <-; auto using bok_blift.
Qed.

Lemma with_of_complete B T1 T2 : bin (TWith T1 T2) B ->
  exists B1 B2, with_of B = Some (B1, B2) /\ bin T1 B1 /\ bin T2 B2.
Proof.
  destruct B as [[]| | | | | |]; cbn; intros H; try contradiction;
    try discriminate.
  - injection H as -> ->. eauto using bin_blift.
  - destruct H as [H1 H2]. eauto.
Qed.

Lemma with_of_ok B B1 B2 : with_of B = Some (B1, B2) -> bok B ->
  bok B1 /\ bok B2.
Proof.
  destruct B as [[]| | | | | |]; cbn; intros E; try discriminate;
    injection E as <- <-; auto using bok_blift.
Qed.

Lemma mon_of_complete B r T : bin (TMon r T) B ->
  exists b C, mon_of B = Some (b, C) /\ sat r b /\ bin T C.
Proof.
  destruct B as [[]| | | | | |]; cbn; intros H; try contradiction;
    try discriminate.
  - injection H as -> ->. do 2 eexists. split; [reflexivity|].
    split; [apply le_refl | reflexivity].
  - destruct H as [H1 H2]. eauto.
Qed.

Lemma bang_of_complete B s A : bin (TBang s A) B -> bang_of B = Some s.
Proof.
  destruct B as [[]| | | | | |]; cbn; intros H; try contradiction;
    try discriminate.
  - injection H as -> ->. reflexivity.
  - destruct H as [-> _]. reflexivity.
Qed.
