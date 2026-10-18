(** Syntax of classical processes, a calculus of binary sessions typed
    by classical linear logic: session types and their duals, processes
    whose channels are de Bruijn indices, renaming of channels, and the
    test for whether a channel occurs.

    Source: Written here, following the multiplicative and additive
    fragment of Wadler (Propositions as Sessions, ICFP 2012; JFP 24(2-3),
    2014), after Caires and Pfenning (Session Types as Intuitionistic
    Linear Propositions, CONCUR 2010). Forwarding, the exponentials and
    the quantifiers are left out. Channels are de Bruijn indices
    (Indagationes Mathematicae 34, 1972), as in `Linear/Syntax.v`; no
    substitution is needed, since reduction only renames channels.

    System: Session. Layer: syntax.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Bool.

(** * Session types *)

(** [One] and [Bot] close and wait for the end of a session; [Tensor A
    B] sends a channel of type [A] and continues as [B], and [Par A B]
    receives one; [Plus A B] selects a branch and [With A B] offers
    both. *)
Inductive sty : Type :=
| One : sty
| Bot : sty
| Tensor : sty -> sty -> sty
| Par : sty -> sty -> sty
| Plus : sty -> sty -> sty
| With : sty -> sty -> sty.

(** The two endpoints of a channel have dual types. *)
Fixpoint dual (A : sty) : sty :=
  match A with
  | One => Bot
  | Bot => One
  | Tensor A B => Par (dual A) (dual B)
  | Par A B => Tensor (dual A) (dual B)
  | Plus A B => With (dual A) (dual B)
  | With A B => Plus (dual A) (dual B)
  end.

Lemma dual_involutive A : dual (dual A) = A.
Proof. induction A; simpl; congruence. Qed.

(** * Processes *)

(** [send x P Q] is Wadler's [x[y].(P | Q)]: it sends a fresh channel,
    bound to index 0 in [P], and continues as [Q]. [recv x P] is
    [x(y).P], binding the received channel to index 0 in [P]. [cut A P
    Q] is [νx:A.(P | Q)], binding the new channel to index 0 in both. *)
Inductive proc : Type :=
| close : nat -> proc
| wait : nat -> proc -> proc
| send : nat -> proc -> proc -> proc
| recv : nat -> proc -> proc
| selL : nat -> proc -> proc
| selR : nat -> proc -> proc
| offer : nat -> proc -> proc -> proc
| cut : sty -> proc -> proc -> proc.

(** * Renaming *)

Definition up_ren (xi : nat -> nat) (x : nat) : nat :=
  match x with
  | 0 => 0
  | S n => S (xi n)
  end.

Fixpoint ren (xi : nat -> nat) (P : proc) : proc :=
  match P with
  | close x => close (xi x)
  | wait x P => wait (xi x) (ren xi P)
  | send x P Q => send (xi x) (ren (up_ren xi) P) (ren xi Q)
  | recv x P => recv (xi x) (ren (up_ren xi) P)
  | selL x P => selL (xi x) (ren xi P)
  | selR x P => selR (xi x) (ren xi P)
  | offer x P Q => offer (xi x) (ren xi P) (ren xi Q)
  | cut A P Q => cut A (ren (up_ren xi) P) (ren (up_ren xi) Q)
  end.

(** Exchange of the two innermost channels. *)
Definition swap (x : nat) : nat :=
  match x with
  | 0 => 1
  | 1 => 0
  | n => n
  end.

Lemma up_ren_ext xi zeta :
  (forall x, xi x = zeta x) -> forall x, up_ren xi x = up_ren zeta x.
Proof. intros H [|n]; simpl; congruence. Qed.

Lemma ren_ext P : forall xi zeta,
  (forall x, xi x = zeta x) -> ren xi P = ren zeta P.
Proof.
  induction P; intros xi zeta H; simpl; f_equal; auto using up_ren_ext.
Qed.

Lemma ren_id P : forall xi, (forall x, xi x = x) -> ren xi P = P.
Proof.
  assert (Hup : forall xi, (forall x, xi x = x) ->
    forall x, up_ren xi x = x) by (intros xi H [|n]; simpl; congruence).
  induction P; intros xi H; simpl; f_equal; auto.
Qed.

(** The channel of a process's first action; a cut has none. *)
Definition subject (P : proc) : option nat :=
  match P with
  | close x | wait x _ | send x _ _ | recv x _ | selL x _ | selR x _
  | offer x _ _ => Some x
  | cut _ _ _ => None
  end.

(** * Occurrence *)

(** [occurs k P]: channel [k] is free in [P]. *)
Fixpoint occurs (k : nat) (P : proc) : bool :=
  match P with
  | close x => x =? k
  | wait x P => (x =? k) || occurs k P
  | send x P Q => (x =? k) || occurs (S k) P || occurs k Q
  | recv x P => (x =? k) || occurs (S k) P
  | selL x P | selR x P => (x =? k) || occurs k P
  | offer x P Q => (x =? k) || occurs k P || occurs k Q
  | cut _ P Q => occurs (S k) P || occurs (S k) Q
  end.

Example occurs_example :
  occurs 0 (cut One (close 0) (wait 0 (close 1))) = true /\
  occurs 1 (cut One (close 0) (wait 0 (close 1))) = false.
Proof. split; reflexivity. Qed.
