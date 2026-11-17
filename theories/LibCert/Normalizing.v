(** Certificates of the Norm column of the system map. A system's Norm
    cell states that each typed term is related to a normal one: one
    record, [Normalizing], over the system's own typing judgment
    [Ty G t A], that [t] has type [A] in the context [G], a relation
    [Rel G t n A] between a term and its normal form, and a predicate
    [normal G A n] of normal forms. The relation is the system's
    reduction, or its judgmental equality where normalization is stated
    up to it; normality may depend on the type, as in the cubical rows,
    whose normal forms are read at a type's shape. A system that
    normalizes only closed terms gives [unit] as its sort of contexts,
    and one whose judgments have no type gives [unit] as its sort of
    types. A system whose judgments live in [Type] gives them through
    [inhabited]. The file ends with a toy language of booleans and
    negation, and an instance of the record.

    Source: Written here (owner request of 2026-11-16, recorded in
    docs/process/decisions.md, item 5), after the Cons column's records
    (Consistency.v).

    System: LibCert. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Relation_Operators.

(** * The record *)

(** Each term of type [A] in [G] is related to a normal form at [A]. *)
Record Normalizing {ctx term type : Type} (Ty : ctx -> term -> type -> Prop)
  (Rel : ctx -> term -> term -> type -> Prop) (normal : ctx -> type -> term -> Prop) :
  Prop := {
  normalizing : forall G t A, Ty G t A -> exists n, normal G A n /\ Rel G t n A
}.

Arguments normalizing {ctx term type Ty Rel normal} _ _ _ _ _.

(** * A toy instance *)

(** Closed terms of a language with booleans and negation. *)
Inductive ntoy_tm : Set := ntoy_true | ntoy_false | ntoy_not (t : ntoy_tm).

(** Its one type, of booleans: every term has it. *)
Definition ntoy_ty (_ : unit) (_ : ntoy_tm) (_ : unit) : Prop := True.

(** Its reduction: negation of a boolean, under any number of
    negations. *)
Inductive ntoy_step : ntoy_tm -> ntoy_tm -> Prop :=
| ntoy_not_true : ntoy_step (ntoy_not ntoy_true) ntoy_false
| ntoy_not_false : ntoy_step (ntoy_not ntoy_false) ntoy_true
| ntoy_not_cong t u : ntoy_step t u -> ntoy_step (ntoy_not t) (ntoy_not u).

(** Its normal forms: the two booleans. *)
Definition ntoy_normal (_ : unit) (_ : unit) (n : ntoy_tm) : Prop :=
  n = ntoy_true \/ n = ntoy_false.

(** Reduction under a negation. *)
Lemma ntoy_steps_not t u :
  clos_refl_trans _ ntoy_step t u ->
  clos_refl_trans _ ntoy_step (ntoy_not t) (ntoy_not u).
Proof.
  induction 1; [apply rt_step; constructor; assumption | apply rt_refl |].
  eapply rt_trans; eassumption.
Qed.

Example ntoy_normalizing :
  Normalizing ntoy_ty (fun _ t u _ => clos_refl_trans _ ntoy_step t u) ntoy_normal.
Proof.
  constructor; intros G t A _; induction t as [| | t IH].
  - exists ntoy_true; split; [left; reflexivity | apply rt_refl].
  - exists ntoy_false; split; [right; reflexivity | apply rt_refl].
  - destruct IH as [n [[-> | ->] Hn]].
    + exists ntoy_false; split; [right; reflexivity |].
      eapply rt_trans; [apply ntoy_steps_not, Hn | apply rt_step; constructor].
    + exists ntoy_true; split; [left; reflexivity |].
      eapply rt_trans; [apply ntoy_steps_not, Hn | apply rt_step; constructor].
Qed.
