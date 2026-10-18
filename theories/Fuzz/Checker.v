(** A checker for Fuzz, proved sound and complete against typing and
    sensitivity together, so both are decidable. Instead of guessing
    sensitivity vectors, it infers the least vector a term allows and
    compares the given one with it.

    Source: Written here, following the synthesizing checker of
    `Graded/Checker.v`, with the sensitivity inference of
    `Fuzz/SensInference.v`.

    System: Fuzz. Layer: algorithms.
    Dependencies: Fuzz.Grade, Fuzz.Syntax, Fuzz.Typing,
    Fuzz.Sensitivity, Fuzz.SensInference, Stdlib.

    License: MIT. *)

From Stdlib Require Import Qcanon List Bool Arith Lia.
From Loquat.Fuzz Require Import Grade Syntax Typing Sensitivity SensInference.
Import ListNotations.
Local Open Scope nat_scope.

Implicit Types (G : ctx) (t u : tm) (A B : ty).

(** * Equality of sensitivities and types *)

Definition nnq_eq_dec (a b : nnq) : {a = b} + {a <> b}.
Proof.
  destruct (Qc_eq_dec (nval a) (nval b)) as [H | H];
    [left; now apply nnq_eq | right; intros ->; now apply H].
Defined.

Definition grade_eq_dec (r s : grade) : {r = s} + {r <> s}.
Proof. decide equality. apply nnq_eq_dec. Defined.

Definition ty_eq_dec A B : {A = B} + {A <> B}.
Proof. decide equality; apply grade_eq_dec. Defined.

(** * Type synthesis *)

Fixpoint infer G t : option ty :=
  match t with
  | var x => nth_error G x
  | lam A t =>
      match infer (A :: G) t with
      | Some B => Some (TArr A B)
      | None => None
      end
  | app t u =>
      match infer G t, infer G u with
      | Some (TArr A B), Some A' => if ty_eq_dec A A' then Some B else None
      | _, _ => None
      end
  | pair t u =>
      match infer G t, infer G u with
      | Some A, Some B => Some (TTensor A B)
      | _, _ => None
      end
  | letpair t u =>
      match infer G t with
      | Some (TTensor A B) => infer (B :: A :: G) u
      | _ => None
      end
  | box s t =>
      match infer G t with
      | Some A => Some (TBang s A)
      | None => None
      end
  | letbox s t u =>
      match infer G t with
      | Some (TBang s' A) =>
          if grade_eq_dec s s' then infer (A :: G) u else None
      | _ => None
      end
  | const _ => Some TNum
  | add t u =>
      match infer G t, infer G u with
      | Some TNum, Some TNum => Some TNum
      | _, _ => None
      end
  end.

Theorem infer_sound G t A : infer G t = Some A -> has_type G t A.
Proof.
  revert G A.
  induction t as [x | A0 t IH | t IHt u IHu | t IHt u IHu | t IHt u IHu
                 | s t IH | s t IHt u IHu | q | t IHt u IHu];
    intros G A H; simpl in H.
  - now constructor.
  - destruct (infer (A0 :: G) t) as [B|] eqn:E; [|discriminate].
    injection H as <-. constructor. now apply IH.
  - destruct (infer G t) as [[| A1 B | | ]|] eqn:Et; try discriminate.
    destruct (infer G u) as [A'|] eqn:Eu; try discriminate.
    destruct (ty_eq_dec A1 A') as [<-|]; [|discriminate].
    injection H as <-. econstructor; [apply IHt | apply IHu]; eassumption.
  - destruct (infer G t) as [A1|] eqn:Et; try discriminate.
    destruct (infer G u) as [B1|] eqn:Eu; try discriminate.
    injection H as <-. constructor; auto.
  - destruct (infer G t) as [[| | A1 B1 | ]|] eqn:Et; try discriminate.
    econstructor; [apply IHt; eassumption | apply IHu, H].
  - destruct (infer G t) as [A1|] eqn:E; [|discriminate].
    injection H as <-. constructor. now apply IH.
  - destruct (infer G t) as [[| | | s' A1]|] eqn:Et; try discriminate.
    destruct (grade_eq_dec s s') as [<-|]; [|discriminate].
    econstructor; [apply IHt; eassumption | apply IHu, H].
  - injection H as <-. constructor.
  - destruct (infer G t) as [[| | | ]|] eqn:Et; try discriminate.
    destruct (infer G u) as [[| | | ]|] eqn:Eu; try discriminate.
    injection H as <-. constructor; auto.
Qed.

Theorem infer_complete G t A : has_type G t A -> infer G t = Some A.
Proof.
  induction 1; simpl; repeat match goal with H : infer _ _ = _ |- _ =>
    rewrite H; clear H end; try reflexivity; try assumption.
  - now destruct (ty_eq_dec A A).
  - now destruct (grade_eq_dec s s).
Qed.

(** * The checker *)

(** A list of sensitivities, one for each variable of a context, read
    as a vector that is [gzero] past its end. *)
Definition vof (gs : list grade) : vec := fun y => nth y gs gzero.

Definition check (gs : list grade) G t A : bool :=
  match infer G t with
  | Some B => if ty_eq_dec B A then true else false
  | None => false
  end &&
  uok t &&
  forallb (fun y => le_b (uvec t y) (vof gs y)) (seq 0 (length gs)).

Theorem check_correct gs G t A :
  length gs = length G ->
  check gs G t A = true <-> has_type G t A /\ sens (vof gs) t.
Proof.
  intros Hlen. unfold check. rewrite sens_inference, !andb_true_iff.
  rewrite forallb_forall. split.
  - intros [[Hty Ho] Hle].
    destruct (infer G t) as [B|] eqn:E; [|discriminate].
    destruct (ty_eq_dec B A) as [<-|]; [|discriminate].
    assert (HA : has_type G t B) by now apply infer_sound.
    split; [exact HA | split; [exact Ho |]]. intros y.
    destruct (Nat.ltb_spec y (length gs)) as [Hy | Hy].
    + apply le_b_spec, Hle, in_seq. lia.
    + unfold vof. rewrite nth_overflow by exact Hy.
      rewrite (uvec_scoped _ _ _ HA) by lia. apply le_refl.
  - intros [HA [Ho Hle]]. rewrite (infer_complete _ _ _ HA).
    destruct (ty_eq_dec A A) as [_|]; [| congruence].
    split; [split; [reflexivity | exact Ho] |]. intros y _.
    apply le_b_spec, Hle.
Qed.

Theorem check_dec gs G t A :
  length gs = length G ->
  {has_type G t A /\ sens (vof gs) t} +
  {~ (has_type G t A /\ sens (vof gs) t)}.
Proof.
  intros Hlen. destruct (check gs G t A) eqn:E.
  - left. now apply (check_correct gs G t A Hlen).
  - right. intros H. apply (check_correct gs G t A Hlen) in H. congruence.
Defined.

(** * Examples *)

(** [double] of `Fuzz/Typing.v` is closed; [x + x] is 2-sensitive in
    [x] and not 1-sensitive. *)
Example double_checks :
  check [] [] double (TArr (TBang two TNum) TNum) = true.
Proof. reflexivity. Qed.

Example add_self_checks :
  check [two] [TNum] (add (var 0) (var 0)) TNum = true.
Proof. reflexivity. Qed.

Example add_self_rejected :
  check [gone] [TNum] (add (var 0) (var 0)) TNum = false.
Proof. reflexivity. Qed.
