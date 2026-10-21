(** Patterns of types for the λ-calculus with a cost monad: a type
    whose every grade is either exact or only bounded below, standing
    for all the types it matches, with the intersection of two
    patterns. They describe the many types that [T_sub] gives a term.

    Source: Written here, for the checker in `Cost/Checker.v`; the
    intersection plays the part of the meet of algorithmic subtyping in
    Pierce, Types and Programming Languages, first edition (2002),
    chapter 16 (cited from memory).

    System: Cost. Layer: algorithms.
    Dependencies: Cost.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Bool Lia.
From Loquat.Cost Require Import Syntax.

(** * Type equality *)

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality. apply Nat.eq_dec. Defined. (* computes: a decider, run by reduction *)

(** * Patterns *)

(** A grade is [Exact n], or [AtLeast n] for every grade from [n]. *)
Inductive grade : Type :=
| Exact : nat -> grade
| AtLeast : nat -> grade.

(** A pattern is a type with a [grade] at each monad; a domain is a
    type, since an annotation fixes it. *)
Inductive pat : Type :=
| PBool : pat
| PArr : ty -> pat -> pat
| PM : grade -> pat -> pat.

Definition in_grade (n : nat) (g : grade) : bool :=
  match g with
  | Exact m => Nat.eqb n m
  | AtLeast m => Nat.leb m n
  end.

Definition grade_min (g : grade) : nat :=
  match g with
  | Exact m | AtLeast m => m
  end.

(** [mem T P]: the type [T] matches the pattern [P]. *)
Fixpoint mem (T : ty) (P : pat) : bool :=
  match T, P with
  | TBool, PBool => true
  | TArr A B, PArr A' P => (if ty_eq_dec A A' then true else false) && mem B P
  | TM n A, PM g P => in_grade n g && mem A P
  | _, _ => false
  end.

(** The pattern of exactly one type. *)
Fixpoint exact (A : ty) : pat :=
  match A with
  | TBool => PBool
  | TArr A B => PArr A (exact B)
  | TM n A => PM (Exact n) (exact A)
  end.

(** [flex P] adds the larger bounds that [T_sub] gives at the top. *)
Definition flex (P : pat) : pat :=
  match P with
  | PM g Q => PM (AtLeast (grade_min g)) Q
  | _ => P
  end.

Definition grade_inter (g g' : grade) : option grade :=
  match g, g' with
  | Exact n, Exact m => if Nat.eqb n m then Some (Exact n) else None
  | Exact n, AtLeast m | AtLeast m, Exact n =>
      if Nat.leb m n then Some (Exact n) else None
  | AtLeast n, AtLeast m => Some (AtLeast (Nat.max n m))
  end.

(** [inter P Q] matches the types that match both, or is [None] when
    no type does. *)
Fixpoint inter (P Q : pat) : option pat :=
  match P, Q with
  | PBool, PBool => Some PBool
  | PArr A P, PArr A' Q =>
      if ty_eq_dec A A' then
        match inter P Q with Some R => Some (PArr A R) | None => None end
      else None
  | PM g P, PM g' Q =>
      match grade_inter g g', inter P Q with
      | Some h, Some R => Some (PM h R)
      | _, _ => None
      end
  | _, _ => None
  end.

(** * Patterns and their types *)

Lemma ty_eq_dec_refl (A : ty) : (if ty_eq_dec A A then true else false) = true.
Proof. destruct (ty_eq_dec A A); congruence. Qed.

Lemma in_grade_min g : in_grade (grade_min g) g = true.
Proof. destruct g; simpl; [apply Nat.eqb_refl | apply Nat.leb_refl]. Qed.

Lemma in_grade_le n g : in_grade n g = true -> grade_min g <= n.
Proof.
  destruct g; simpl; intros H;
    [apply Nat.eqb_eq in H | apply Nat.leb_le in H]; lia.
Qed.

Lemma mem_exact A : mem A (exact A) = true.
Proof.
  induction A; simpl; rewrite ?ty_eq_dec_refl, ?Nat.eqb_refl; auto.
Qed.

Lemma mem_exact_eq T A : mem T (exact A) = true -> T = A.
Proof.
  revert T; induction A; intros [] H; simpl in H; try discriminate; auto.
  - destruct (ty_eq_dec _ A1); [subst | discriminate].
    f_equal. now apply IHA2.
  - apply andb_true_iff in H as [Hn H]. apply Nat.eqb_eq in Hn as ->.
    f_equal. now apply IHA.
Qed.

Lemma mem_flex T P : mem T P = true -> mem T (flex P) = true.
Proof.
  destruct P, T; simpl; auto. intros H.
  apply andb_true_iff in H as [Hn H]. rewrite H, andb_true_r.
  apply Nat.leb_le, in_grade_le, Hn.
Qed.

Lemma flex_up P m n A : mem (TM m A) (flex P) = true -> m <= n ->
  mem (TM n A) (flex P) = true.
Proof.
  destruct P; simpl; try discriminate. intros H Hle.
  apply andb_true_iff in H as [Hm H]. rewrite H, andb_true_r.
  apply Nat.leb_le in Hm. apply Nat.leb_le. lia.
Qed.

(** A type of [flex P] is a type of [P], or a larger bound of one. *)
Lemma flex_mem T P : mem T (flex P) = true ->
  mem T P = true \/
  exists m n A, T = TM n A /\ mem (TM m A) P = true /\ m <= n.
Proof.
  destruct P as [| | g Q]; auto. destruct T as [| | n A]; try discriminate.
  simpl. intros H. apply andb_true_iff in H as [Hn H].
  right. exists (grade_min g), n, A. rewrite in_grade_min, H.
  split; [reflexivity | split; [reflexivity |]]. now apply Nat.leb_le.
Qed.

Lemma grade_inter_sound g g' h n :
  grade_inter g g' = Some h -> in_grade n h = true ->
  in_grade n g = true /\ in_grade n g' = true.
Proof.
  destruct g as [a | a], g' as [b | b]; simpl; intros E Hn;
    repeat match goal with
    | E : (if ?c then _ else _) = _ |- _ => destruct c eqn:?; [| discriminate]
    end;
    injection E as <-; simpl in Hn;
    rewrite ?Nat.eqb_eq, ?Nat.leb_le in *; lia.
Qed.

Lemma grade_inter_complete g g' n :
  in_grade n g = true -> in_grade n g' = true ->
  exists h, grade_inter g g' = Some h /\ in_grade n h = true.
Proof.
  destruct g as [a | a], g' as [b | b]; simpl; intros H H';
    rewrite ?Nat.eqb_eq, ?Nat.leb_le in *; subst.
  - rewrite Nat.eqb_refl. eexists; split; [reflexivity |]. apply Nat.eqb_refl.
  - apply Nat.leb_le in H' as ->. eexists; split; [reflexivity |].
    apply Nat.eqb_refl.
  - apply Nat.leb_le in H as ->. eexists; split; [reflexivity |].
    apply Nat.eqb_refl.
  - eexists; split; [reflexivity |]. apply Nat.leb_le. lia.
Qed.

Lemma inter_sound P Q R T : inter P Q = Some R -> mem T R = true ->
  mem T P = true /\ mem T Q = true.
Proof.
  revert Q R T; induction P as [| A P IH | g P IH];
    intros [| A' Q | g' Q] R T E H; simpl in E; try discriminate.
  - now injection E as <-.
  - destruct (ty_eq_dec A A') as [<- |]; [| discriminate].
    destruct (inter P Q) as [R' |] eqn:E'; [| discriminate].
    injection E as <-. destruct T; try discriminate. simpl in *.
    apply andb_true_iff in H as [HA H]. rewrite HA.
    now apply (IH _ _ _ E') in H as [-> ->].
  - destruct (grade_inter g g') as [h |] eqn:Eg; [| discriminate].
    destruct (inter P Q) as [R' |] eqn:E'; [| discriminate].
    injection E as <-. destruct T; try discriminate. simpl in *.
    apply andb_true_iff in H as [Hn H].
    apply (grade_inter_sound _ _ _ _ Eg) in Hn as [-> ->].
    now apply (IH _ _ _ E') in H as [-> ->].
Qed.

Lemma inter_complete P Q T : mem T P = true -> mem T Q = true ->
  exists R, inter P Q = Some R /\ mem T R = true.
Proof.
  revert P Q; induction T as [| A _ B IH | n A IH];
    intros [| A1 P | g P] [| A2 Q | g' Q] HP HQ; simpl in *; try discriminate.
  - eauto.
  - destruct (ty_eq_dec A A1) as [<- |]; [| discriminate].
    destruct (ty_eq_dec A A2) as [<- |]; [| discriminate].
    destruct (IH _ _ HP HQ) as [R [-> HR]].
    exists (PArr A R). simpl. now rewrite ty_eq_dec_refl.
  - apply andb_true_iff in HP as [Hg HP], HQ as [Hg' HQ].
    destruct (grade_inter_complete _ _ _ Hg Hg') as [h [-> Hh]].
    destruct (IH _ _ HP HQ) as [R [-> HR]].
    exists (PM h R). simpl. now rewrite Hh, HR.
Qed.

(** Every synthesized pattern is closed under the larger bounds of
    [T_sub]. *)
