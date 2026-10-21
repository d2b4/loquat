(** A type checker for System T with products and sums, proved sound and
    complete against the typing judgment, so typing is decidable.

    Source: Written here, following the type-checking function of
    Pierce, Types and Programming Languages, 2002, chapter 10: synthesis
    for the Church-style terms, checking by synthesis and type equality.
    The bidirectional reading is that of Pierce and Turner (Local Type
    Inference, TOPLAS 22(1), 2000). As in `STLC/Checker.v`.

    System: SystemT. Layer: algorithms.
    Dependencies: SystemT.Syntax, SystemT.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.SystemT Require Import Syntax Typing.
Import ListNotations.

(** * Type equality *)

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality. Defined. (* computes: a decider, run by reduction *)

(** * Synthesis and checking *)

(** [infer G t] synthesizes the type of [t]. Abstractions carry their
    domain and injections the other summand, so every term synthesizes;
    the eliminators compare the types of their parts with [ty_eq_dec]. *)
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
  | tup t u =>
      match infer G t, infer G u with
      | Some A, Some B => Some (TProd A B)
      | _, _ => None
      end
  | prj1 t =>
      match infer G t with
      | Some (TProd A _) => Some A
      | _ => None
      end
  | prj2 t =>
      match infer G t with
      | Some (TProd _ B) => Some B
      | _ => None
      end
  | inj1 B t =>
      match infer G t with
      | Some A => Some (TSum A B)
      | None => None
      end
  | inj2 A t =>
      match infer G t with
      | Some B => Some (TSum A B)
      | None => None
      end
  | cse t u1 u2 =>
      match infer G t with
      | Some (TSum A B) =>
          match infer (A :: G) u1, infer (B :: G) u2 with
          | Some C, Some C' => if ty_eq_dec C C' then Some C else None
          | _, _ => None
          end
      | _ => None
      end
  | zro => Some TNat
  | suc t =>
      match infer G t with
      | Some TNat => Some TNat
      | _ => None
      end
  | nrec z s n =>
      match infer G z, infer G s, infer G n with
      | Some A, Some (TArr TNat (TArr A1 A2)), Some TNat =>
          if ty_eq_dec A A1 then if ty_eq_dec A A2 then Some A else None
          else None
      | _, _, _ => None
      end
  end.

(** [check G t A] holds when [t] synthesizes exactly [A]. *)
Definition check (G : ctx) (t : tm) (A : ty) : bool :=
  match infer G t with
  | Some B => if ty_eq_dec B A then true else false
  | None => false
  end.

Example infer_example :
  infer [] plus = Some (TArr TNat (TArr TNat TNat)).
Proof. reflexivity. Qed.

Example check_rejects :
  check [] (cse zro (var 0) (var 0)) TNat = false.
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
