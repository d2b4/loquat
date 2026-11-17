(** D5's deciders run by [vm_compute]: typing of numerals, conversion
    by computation of addition and multiplication by the recursor, by η
    at the unit type, by projections of pairs, by [J] at reflexivity
    and by the eliminators of booleans and sums, typing at a decoded
    code and conversion of lifted codes, conversion of open terms in a
    context, and a pair of terms that are not convertible.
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

(** The same in a context [Γ], checked first. *)
Definition run_typing_ctx (Γ : context) (A t : term) : bool :=
  match wf_ctx_dec Γ with
  | inl h =>
    match wf_ty_dec Γ A h with
    | inl h' => is_left (typing_dec Γ t A h h')
    | inr _ => false
    end
  | inr _ => false
  end.

Definition run_conv_ctx (Γ : context) (A a b : term) : bool :=
  run_typing_ctx Γ (tId A a b) (tRefl A b).

(** ** Terms *)

Fixpoint num n := match n with 0 => tZero | S n => tSucc (num n) end.

Definition add m n :=
  tNatElim tNat m (tLambda tNat (tLambda tNat (tSucc (tRel 0)))) n.

Definition mul m n :=
  tNatElim tNat tZero (tLambda tNat (tLambda tNat (add (tRel 0) m))) n.

Definition neg := tLambda tBool (tBoolElim tBool tFalse tTrue (tRel 0)).

Fixpoint negs n b := match n with 0 => b | S n => tApp neg (negs n b) end.

(** [n] nested first projections, [J] at reflexivity and sum
    eliminations, each computing to [1]. *)
Fixpoint fsts n :=
  match n with 0 => num 1 | S n => tFst (tPair tNat tNat (fsts n) tZero) end.

Fixpoint js n :=
  match n with
  | 0 => num 1
  | S n => tIdElim tNat tZero tNat (js n) tZero (tRefl tNat tZero)
  end.

Fixpoint sums n :=
  match n with
  | 0 => num 1
  | S n => tSumElim tUnit tUnit tNat (sums n) tZero (tInl tUnit tUnit tTt)
  end.

(** The code of [ℕ → … → ℕ] with [n] arrows, a function of that type,
    and [n] lifts of a code. *)
Fixpoint cprods n :=
  match n with 0 => cNat 0 | S n => cProd (cNat 0) (cprods n) end.

Fixpoint lams n := match n with 0 => tZero | S n => tLambda tNat (lams n) end.

Fixpoint lifts n c := match n with 0 => c | S n => cLift (lifts n c) end.

(** A context of [n] variables of type [ℕ], and [n] successors. *)
Fixpoint nats n := match n with 0 => ε | S n => nats n ,, tNat end.

Fixpoint sucs n t := match n with 0 => t | S n => tSucc (sucs n t) end.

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

Example conv_fsts : run_conv tNat (fsts 20) (num 1) = true.
Proof. vm_compute. reflexivity. Qed.

Example conv_js : run_conv tNat (js 20) (num 1) = true.
Proof. vm_compute. reflexivity. Qed.

Example conv_sums : run_conv tNat (sums 20) (num 1) = true.
Proof. vm_compute. reflexivity. Qed.

(** A function typed at a decoded code, its binders' [ℕ] against the
    code's [tEl (cNat 0)]. *)
Example typing_cprods : run_typing (tEl (cprods 10)) (lams 10) = true.
Proof. vm_compute. reflexivity. Qed.

(** Lifts commute with the code formers. *)
Example conv_lifts :
  run_conv (U 10) (lifts 10 (cProd (cNat 0) (cNat 0)))
    (cProd (cNat 10) (cNat 10)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Addition computes on an open term, here the context's first
    variable. *)
Example conv_open_add :
  run_conv_ctx (nats 20) tNat (add (tRel 19) (num 10)) (sucs 10 (tRel 19))
  = true.
Proof. vm_compute. reflexivity. Qed.

Example conv_open_add_not :
  run_conv_ctx (nats 20) tNat (add (tRel 19) (num 10)) (sucs 10 (tRel 18))
  = false.
Proof. vm_compute. reflexivity. Qed.
