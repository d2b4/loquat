(** A type checker for Church-style System F, proved sound and complete
    against the typing judgment, so typing is decidable.

    Source: Written here, following the type-checking function of
    Pierce, Types and Programming Languages, 2002, chapter 10, extended
    to type abstraction and application as in chapter 23: the terms
    carry their types, so every term synthesizes. As in
    `STLC/Checker.v`.

    System: SystemF. Layer: algorithms.
    Dependencies: SystemF.Syntax, SystemF.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.SystemF Require Import Syntax Typing.
Import ListNotations.

(** * Type equality *)

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality; apply PeanoNat.Nat.eq_dec. Defined. (* computes: a decider, run by reduction *)

(** * Synthesis and checking *)

(** [infer G t] synthesizes the type of [t]. Application compares the
    argument's type with the domain using [ty_eq_dec]; type application
    instantiates the bound variable. *)
Fixpoint infer (G : ctx) (t : tm) : option ty :=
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
  | tlam t =>
      match infer (shift_ctx G) t with
      | Some A => Some (TAll A)
      | None => None
      end
  | tapp t B =>
      match infer G t with
      | Some (TAll A) => Some (subst1_ty B A)
      | _ => None
      end
  end.

(** [check G t A] holds when [t] synthesizes exactly [A]. *)
Definition check (G : ctx) (t : tm) (A : ty) : bool :=
  match infer G t with
  | Some B => if ty_eq_dec B A then true else false
  | None => false
  end.

Example infer_example :
  infer [] (app (tapp poly_id id_ty) poly_id) = Some id_ty.
Proof. reflexivity. Qed.

Example check_rejects :
  check [] (tapp (lam id_ty (var 0)) id_ty) id_ty = false.
Proof. reflexivity. Qed.

(** * Soundness *)

Theorem infer_sound G t A : infer G t = Some A -> has_type G t A.
Proof.
  revert G A.
  induction t; intros G A H; simpl in H;
    repeat match type of H with
    | context [match ?e with _ => _ end] =>
        let E := fresh "E" in destruct e eqn:E; try discriminate
    end;
    subst; try injection H as <-; econstructor; eauto.
Qed.

(** * Completeness *)

Theorem infer_complete G t A : has_type G t A -> infer G t = Some A.
Proof.
  induction 1; simpl;
    repeat match goal with
    | IH : infer ?D ?u = _ |- context [infer ?D ?u] => rewrite IH; cbn
    end;
    repeat match goal with
    | |- context [ty_eq_dec ?a ?b] =>
        destruct (ty_eq_dec a b); [| contradiction]
    end;
    auto.
Qed.

(** Church-style terms have at most one type in a context. *)
Corollary type_unique G t A B :
  has_type G t A -> has_type G t B -> A = B.
Proof.
  intros HA HB. apply infer_complete in HA, HB. congruence.
Qed.

(** * Decidability *)

Theorem check_correct G t A : check G t A = true <-> has_type G t A.
Proof.
  unfold check. split.
  - destruct (infer G t) as [B|] eqn:E; [|discriminate].
    destruct (ty_eq_dec B A) as [<-|]; [|discriminate].
    intros _. now apply infer_sound.
  - intros H. rewrite (infer_complete _ _ _ H).
    now destruct (ty_eq_dec A A).
Qed.

Theorem has_type_dec G t A : {has_type G t A} + {~ has_type G t A}.
Proof.
  destruct (check G t A) eqn:E.
  - left. now apply check_correct.
  - right. intros H. apply check_correct in H. congruence.
Defined. (* computes: a decider, run by reduction *)
