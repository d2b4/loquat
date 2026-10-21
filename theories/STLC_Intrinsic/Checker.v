(** A type checker for the intrinsically typed simply typed λ-calculus:
    an elaborator from untyped terms with type annotations into typed
    terms, proved sound and complete against erasure, so typability is
    decidable.

    Source: Written here, following the type-checking function of
    Pierce, Types and Programming Languages, 2002, chapter 10, as
    `STLC/Checker.v` does, with its result a typed term, as in the
    elaboration of Altenkirch and Reus (Monadic Presentations of Lambda
    Terms Using Generalized Inductive Types, CSL 1999).

    System: STLC_Intrinsic. Layer: algorithms.
    Dependencies: STLC_Intrinsic.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Eqdep_dec.
From Loquat.STLC_Intrinsic Require Import Syntax.
Import ListNotations.

(** * Untyped terms and erasure *)

(** The terms of `STLC/Syntax.v`: de Bruijn indices, abstractions
    annotated with their domain. *)
Inductive raw : Type :=
| rvar : nat -> raw
| rlam : ty -> raw -> raw
| rapp : raw -> raw -> raw
| rtru : raw
| rfls : raw
| rite : raw -> raw -> raw -> raw.

Fixpoint idx_nat {G A} : idx G A -> nat :=
  match G with
  | [] => fun x => match x with end
  | B :: G => fun x => match x with inl _ => 0 | inr y => S (idx_nat y) end
  end.

(** Erasure forgets the types, keeping the annotation on each
    abstraction. *)
Fixpoint erase {G A} (t : tm G A) : raw :=
  match t with
  | @var _ _ x => rvar (idx_nat x)
  | @lam _ A _ t => rlam A (erase t)
  | app t u => rapp (erase t) (erase u)
  | tru => rtru
  | fls => rfls
  | ite c t e => rite (erase c) (erase t) (erase e)
  end.

(** * Elaboration *)

(** A typed term with its type. *)
Definition typed (G : ctx) : Type := { A : ty & tm G A }.

Fixpoint lookup (G : ctx) (n : nat) : option { A : ty & idx G A } :=
  match G with
  | [] => None
  | B :: G =>
      match n with
      | 0 => Some (existT _ B here)
      | S n =>
          match lookup G n with
          | Some (existT _ A x) => Some (existT _ A (there x))
          | None => None
          end
      end
  end.

(** View a term at type [B], if [B] is its type. *)
Definition cast {G A} (B : ty) (t : tm G A) : option (tm G B) :=
  match ty_eq_dec A B with
  | left e => Some (eq_rect A (tm G) t B e)
  | right _ => None
  end.

Fixpoint elab (G : ctx) (r : raw) : option (typed G) :=
  match r with
  | rvar n =>
      match lookup G n with
      | Some (existT _ A x) => Some (existT _ A (var x))
      | None => None
      end
  | rlam A r =>
      match elab (A :: G) r with
      | Some (existT _ B t) => Some (existT _ (TArr A B) (lam t))
      | None => None
      end
  | rapp r1 r2 =>
      match elab G r1, elab G r2 with
      | Some (existT _ T t), Some (existT _ _ u) =>
          match T return tm G T -> option (typed G) with
          | TArr A B => fun t =>
              match cast A u with
              | Some u => Some (existT _ B (app t u))
              | None => None
              end
          | TBool => fun _ => None
          end t
      | _, _ => None
      end
  | rtru => Some (existT _ TBool tru)
  | rfls => Some (existT _ TBool fls)
  | rite r0 r1 r2 =>
      match elab G r0, elab G r1, elab G r2 with
      | Some (existT _ _ c), Some (existT _ A t), Some (existT _ _ e) =>
          match cast TBool c, cast A e with
          | Some c, Some e => Some (existT _ A (ite c t e))
          | _, _ => None
          end
      | _, _, _ => None
      end
  end.

(** [check G r A] holds when [r] elaborates at type [A]. *)
Definition check (G : ctx) (r : raw) (A : ty) : bool :=
  match elab G r with
  | Some (existT _ B _) => if ty_eq_dec B A then true else false
  | None => false
  end.

Example elab_example :
  elab [] (rlam TBool (rite (rvar 0) rfls rtru))
  = Some (existT _ (TArr TBool TBool) neg).
Proof. reflexivity. Qed.

Example check_rejects : check [] (rapp rtru rfls) TBool = false.
Proof. reflexivity. Qed.

(** * Soundness *)

Lemma cast_erase G A B (t : tm G A) t' :
  cast B t = Some t' -> erase t' = erase t.
Proof.
  unfold cast. destruct (ty_eq_dec A B) as [e |]; [| discriminate].
  destruct e. now injection 1 as <-.
Qed.

Lemma lookup_sound G n p : lookup G n = Some p -> idx_nat (projT2 p) = n.
Proof.
  revert n p; induction G as [| B G IH]; intros [| n] p H; simpl in H;
    try discriminate.
  - now injection H as <-.
  - destruct (lookup G n) as [[A x] |] eqn:E; [| discriminate].
    injection H as <-. simpl. f_equal. apply (IH n (existT _ A x) E).
Qed.

Theorem elab_sound G r p : elab G r = Some p -> erase (projT2 p) = r.
Proof.
  revert G p;
    induction r as [n | A r IH | r1 IH1 r2 IH2 | | | r0 IH0 r1 IH1 r2 IH2];
    intros G p H; simpl in H.
  - destruct (lookup G n) as [[A x] |] eqn:E; [| cbn in H; discriminate].
    injection H as <-. simpl. f_equal. apply (lookup_sound _ _ _ E).
  - destruct (elab (A :: G) r) as [[B t] |] eqn:E; [| cbn in H; discriminate].
    injection H as <-. simpl. f_equal. apply (IH _ _ E).
  - destruct (elab G r1) as [[T t] |] eqn:E1; [| cbn in H; discriminate].
    destruct (elab G r2) as [[A' u] |] eqn:E2; [| cbn in H; discriminate].
    destruct T as [| A B]; [cbn in H; discriminate |].
    destruct (cast A u) as [u' |] eqn:Ec; [| cbn in H; discriminate].
    injection H as <-. simpl. f_equal; [apply (IH1 _ _ E1) |].
    rewrite (cast_erase _ _ _ _ _ Ec). apply (IH2 _ _ E2).
  - now injection H as <-.
  - now injection H as <-.
  - destruct (elab G r0) as [[C c] |] eqn:E0; [| cbn in H; discriminate].
    destruct (elab G r1) as [[A t] |] eqn:E1; [| cbn in H; discriminate].
    destruct (elab G r2) as [[A' e] |] eqn:E2; [| cbn in H; discriminate].
    destruct (cast TBool c) as [c' |] eqn:Ec; [| cbn in H; discriminate].
    destruct (cast A e) as [e' |] eqn:Ee; [| cbn in H; discriminate].
    injection H as <-. simpl. f_equal.
    + rewrite (cast_erase _ _ _ _ _ Ec). apply (IH0 _ _ E0).
    + apply (IH1 _ _ E1).
    + rewrite (cast_erase _ _ _ _ _ Ee). apply (IH2 _ _ E2).
Qed.

(** * Completeness *)

Lemma cast_same G A (t : tm G A) : cast A t = Some t.
Proof.
  unfold cast. destruct (ty_eq_dec A A) as [e | n]; [| contradiction].
  now rewrite (UIP_dec ty_eq_dec e eq_refl).
Qed.

Lemma lookup_complete G A (x : idx G A) :
  lookup G (idx_nat x) = Some (existT _ A x).
Proof.
  induction G as [| B G IH]; [destruct x |].
  destruct x as [e | y]; simpl; [now destruct e | now rewrite IH].
Qed.

(** Every typed term is the elaboration of its erasure. *)
Theorem elab_complete G A (t : tm G A) :
  elab G (erase t) = Some (existT _ A t).
Proof.
  induction t; simpl.
  - now rewrite lookup_complete.
  - now rewrite IHt.
  - rewrite IHt1, IHt2. simpl. now rewrite cast_same.
  - reflexivity.
  - reflexivity.
  - rewrite IHt1, IHt2, IHt3. now rewrite !cast_same.
Qed.

(** Two typed terms with the same erasure have the same type. *)
Corollary type_unique G A B (t : tm G A) (u : tm G B) :
  erase t = erase u -> A = B.
Proof.
  intros H. pose proof (elab_complete _ _ t) as Ht.
  rewrite H, elab_complete in Ht. injection Ht as Ht. congruence.
Qed.

(** * Decidability *)

Theorem check_correct G r A :
  check G r A = true <-> exists t : tm G A, erase t = r.
Proof.
  unfold check. split.
  - destruct (elab G r) as [[B t] |] eqn:E; [| discriminate].
    destruct (ty_eq_dec B A) as [<- |]; [| discriminate].
    intros _. exists t. apply (elab_sound _ _ _ E).
  - intros [t <-]. rewrite elab_complete.
    now destruct (ty_eq_dec A A).
Qed.

Theorem typable_dec G r A :
  {t : tm G A | erase t = r} + {forall t : tm G A, erase t <> r}.
Proof.
  destruct (elab G r) as [[B t] |] eqn:E.
  - destruct (cast A t) as [t' |] eqn:Ec.
    + left. exists t'. rewrite (cast_erase _ _ _ _ _ Ec).
      apply (elab_sound _ _ _ E).
    + right. intros t0 H0. subst r. rewrite elab_complete in E.
      injection E as <- _. now rewrite cast_same in Ec.
  - right. intros t0 H0. subst r. now rewrite elab_complete in E.
Defined. (* computes: a decider, run by reduction *)
