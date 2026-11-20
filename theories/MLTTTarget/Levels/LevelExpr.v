(** Universe levels with variables, for D5-Lvl (part (l1) of
    docs/plans/d5-levels.md): level expressions built from variables,
    numbers, successor and maximum; their value at an assignment of
    natural numbers to the variables ([leval]); constraints [<], [≤]
    and [=] between them and an assignment's satisfaction of a list of
    them ([csat]); level substitution ([lsub]), whose value is the
    value at the composed assignment ([leval_lsub], [csat1_csub]); and
    the entailment of instantiated constraints ([lentails]), the side
    condition of instantiating a declaration.

    Source: Written here, following the scratch file `LevelVars.v` of
    the experiment docs/experiments/level-variables.md (its levels and
    constraints, with `LevelSig.v`'s [leval_ext] and [csat_ext]). The
    level expressions are those of Rocq's universe levels with
    variables, numbers, successor and maximum.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.

(** * Level expressions *)

Inductive lvl : Type :=
  | LVar (n : nat) | LNum (k : nat) | LSucc (e : lvl) | LMax (e1 e2 : lvl).

(** The value of a level at an assignment [s] of the variables. *)
Fixpoint leval (s : nat -> nat) (e : lvl) : nat :=
  match e with
  | LVar n => s n
  | LNum k => k
  | LSucc e => S (leval s e)
  | LMax e1 e2 => Nat.max (leval s e1) (leval s e2)
  end.

Lemma leval_ext s s' e : (forall n, s n = s' n) -> leval s e = leval s' e.
Proof. intros H; induction e; cbn; auto. Qed.

(** * Constraints *)

Inductive cstr : Type := CLt (e1 e2 : lvl) | CLe (e1 e2 : lvl) | CEq (e1 e2 : lvl).

Definition csat1 (s : nat -> nat) (c : cstr) : Prop :=
  match c with
  | CLt e1 e2 => leval s e1 < leval s e2
  | CLe e1 e2 => leval s e1 <= leval s e2
  | CEq e1 e2 => leval s e1 = leval s e2
  end.

(** An assignment satisfies a list of constraints when it satisfies
    each. *)
Definition csat (s : nat -> nat) (C : list cstr) : Prop := forall c, In c C -> csat1 s c.

Lemma csat_ext s s' C : (forall n, s n = s' n) -> csat s C -> csat s' C.
Proof.
  intros H HC c Hc; specialize (HC c Hc); destruct c; cbn in *; rewrite <- !(leval_ext s s');
    auto.
Qed.

(** * Level substitution *)

Fixpoint lsub (th : nat -> lvl) (e : lvl) : lvl :=
  match e with
  | LVar n => th n
  | LNum k => LNum k
  | LSucc e => LSucc (lsub th e)
  | LMax e1 e2 => LMax (lsub th e1) (lsub th e2)
  end.

(** The assignment [s] after the substitution [th]. *)
Definition lcomp (s : nat -> nat) (th : nat -> lvl) : nat -> nat := fun n => leval s (th n).

Arguments lcomp : simpl never.

Lemma leval_lsub s th e : leval s (lsub th e) = leval (lcomp s th) e.
Proof. induction e; cbn; try reflexivity; congruence. Qed.

Definition csub (th : nat -> lvl) (c : cstr) : cstr :=
  match c with
  | CLt e1 e2 => CLt (lsub th e1) (lsub th e2)
  | CLe e1 e2 => CLe (lsub th e1) (lsub th e2)
  | CEq e1 e2 => CEq (lsub th e1) (lsub th e2)
  end.

Lemma csat1_csub s th c : csat1 s (csub th c) <-> csat1 (lcomp s th) c.
Proof. destruct c; cbn; rewrite !leval_lsub; reflexivity. Qed.

(** [C'] entails the constraints [C] instantiated by [th]: every
    assignment meeting [C'] meets [C] after [th]. *)
Definition lentails (C' : list cstr) (th : nat -> lvl) (C : list cstr) : Prop :=
  forall s, csat s C' -> csat (lcomp s th) C.

(** * Examples *)

(** [max(u, 1) = u + 1] holds where [u] is [0], not where it is [1]. *)
Example csat_at_zero : csat (fun _ => 0) (cons (CEq (LMax (LVar 0) (LNum 1)) (LSucc (LVar 0))) nil).
Proof. intros c [<- | []]; cbn; reflexivity. Qed.

Example csat_at_one : ~ csat (fun _ => 1) (cons (CEq (LMax (LVar 0) (LNum 1)) (LSucc (LVar 0))) nil).
Proof. intros H; specialize (H _ (or_introl eq_refl)); cbn in H; discriminate. Qed.

(** [u ≤ v] instantiated at [u := w] and [v := max(w, x)] holds under
    no constraints. *)
Example lentails_max :
  lentails nil (fun n => match n with 0 => LVar 0 | _ => LMax (LVar 0) (LVar 1) end)
    (cons (CLe (LVar 0) (LVar 1)) nil).
Proof. intros s _ c [<- | []]; unfold lcomp; cbn; apply Nat.le_max_l. Qed.
