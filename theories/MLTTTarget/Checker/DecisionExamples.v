(** D5's deciders run by [vm_compute] on closed terms: typing of
    numerals, conversion by computation of addition and multiplication
    by the recursor, by η at the unit type and by the eliminators of
    booleans and sums, and a pair of terms that are not convertible.
    A conversion is tested by typing [tRefl tNat b] at [tId tNat a b],
    which holds exactly when [a] and [b] are convertible. The
    experiment of docs/experiments/decider-timing.md times larger
    instances; these are kept small, so that the file builds in
    seconds.

    Source: Written here.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.Checker Require Import Decidability.

Import DeclarativeTypingData.

(** ** Running the deciders *)

Definition wf_empty : inhabited ([|-[de] ε]) := inhabits connil.

Definition is_left {A B : Type} (x : A + B) : bool :=
  match x with inl _ => true | inr _ => false end.

(** Whether [t] has type [A] in the empty context, [A] being checked
    first. *)
Definition run_typing (A t : term) : bool :=
  match wf_ty_dec ε A wf_empty with
  | inl h => is_left (typing_dec ε t A wf_empty h)
  | inr _ => false
  end.

(** Whether [a] and [b], closed terms of type [A], are convertible. *)
Definition run_conv (A a b : term) : bool :=
  run_typing (tId A a b) (tRefl A b).

(** ** Terms *)

Fixpoint num n := match n with 0 => tZero | S n => tSucc (num n) end.

Definition add m n :=
  tNatElim tNat m (tLambda tNat (tLambda tNat (tSucc (tRel 0)))) n.

Definition mul m n :=
  tNatElim tNat tZero (tLambda tNat (tLambda tNat (add (tRel 0) m))) n.

Definition neg := tLambda tBool (tBoolElim tBool tFalse tTrue (tRel 0)).

Fixpoint negs n b := match n with 0 => b | S n => tApp neg (negs n b) end.

(** ** Examples *)

Example typing_num : run_typing tNat (num 100) = true.
Proof. vm_compute. reflexivity. Qed.

Example typing_not_num : run_typing tBool (num 3) = false.
Proof. vm_compute. reflexivity. Qed.

Example conv_add : run_conv tNat (add (num 20) (num 20)) (num 40) = true.
Proof. vm_compute. reflexivity. Qed.

Example conv_add_not :
  run_conv tNat (add (num 20) (num 20)) (num 41) = false.
Proof. vm_compute. reflexivity. Qed.

Example conv_mul : run_conv tNat (mul (num 5) (num 5)) (num 25) = true.
Proof. vm_compute. reflexivity. Qed.

(** Two functions on the unit type agree by η. *)
Example conv_unit_eta :
  run_conv (tProd tUnit tUnit) (tLambda tUnit (tRel 0)) (tLambda tUnit tTt)
  = true.
Proof. vm_compute. reflexivity. Qed.

Example conv_negs : run_conv tBool (negs 10 tTrue) tTrue = true.
Proof. vm_compute. reflexivity. Qed.

Example conv_sum_elim :
  run_conv tNat
    (tSumElim tUnit tBool tNat tZero (num 1) (tInr tUnit tBool tTrue))
    (num 1) = true.
Proof. vm_compute. reflexivity. Qed.
