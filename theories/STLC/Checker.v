(** A type checker for the simply typed λ-calculus with booleans, proved
    sound and complete against the typing judgment, so typing is
    decidable.

    Source: Written here, following the type-checking function of
    Pierce, Types and Programming Languages, 2002, chapter 10: synthesis
    for the Church-style terms, checking by synthesis and type equality.
    The bidirectional reading is that of Pierce and Turner (Local Type
    Inference, TOPLAS 22(1), 2000).

    System: STLC. Layer: algorithms.
    Dependencies: STLC.Syntax, STLC.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.STLC Require Import Syntax Typing.
Import ListNotations.

(** * Type equality *)

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality. Defined. (* computes: a decider, run by reduction *)

(** * Synthesis and checking *)

(** [infer G t] synthesizes the type of [t]. Abstractions carry their
    domain, so every term synthesizes; the eliminators compare the types
    of their parts with [ty_eq_dec]. *)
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
  | tru => Some TBool
  | fls => Some TBool
  | ite c t e =>
      match infer G c, infer G t, infer G e with
      | Some TBool, Some A, Some A' => if ty_eq_dec A A' then Some A else None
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
  infer [] (lam (TArr TBool TBool) (app (var 0) (ite tru fls tru)))
  = Some (TArr (TArr TBool TBool) TBool).
Proof. reflexivity. Qed.

Example check_rejects :
  check [] (app tru fls) TBool = false.
Proof. reflexivity. Qed.

(** * Soundness *)

Theorem infer_sound G t A : infer G t = Some A -> has_type G t A.
Proof.
  revert G A.
  induction t as [x | A0 t IH | t IHt u IHu | | | c IHc t IHt e IHe];
    intros G A H; simpl in H.
  - now constructor.
  - destruct (infer (A0 :: G) t) as [B|] eqn:E; [|discriminate].
    injection H as <-. constructor. now apply IH.
  - destruct (infer G t) as [[|A1 B]|] eqn:Et; try discriminate.
    destruct (infer G u) as [A'|] eqn:Eu; try discriminate.
    destruct (ty_eq_dec A1 A') as [<-|]; [|discriminate].
    injection H as <-. econstructor; [apply IHt | apply IHu]; eassumption.
  - injection H as <-. constructor.
  - injection H as <-. constructor.
  - destruct (infer G c) as [[|]|] eqn:Ec; try discriminate.
    destruct (infer G t) as [A1|] eqn:Et; try discriminate.
    destruct (infer G e) as [A2|] eqn:Ee; try discriminate.
    destruct (ty_eq_dec A1 A2) as [<-|]; [|discriminate].
    injection H as <-. constructor; auto.
Qed.

(** * Completeness *)

Theorem infer_complete G t A : has_type G t A -> infer G t = Some A.
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G | G | G c t e A Hc IHc Ht IHt He IHe]; simpl.
  - exact Hx.
  - now rewrite IH.
  - rewrite IHt, IHu. now destruct (ty_eq_dec A A).
  - reflexivity.
  - reflexivity.
  - rewrite IHc, IHt, IHe. now destruct (ty_eq_dec A A).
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
