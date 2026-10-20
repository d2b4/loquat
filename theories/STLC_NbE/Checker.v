(** A type checker for the simply typed λ-calculus with booleans that
    builds the typing derivation evaluation needs, proved sound and
    complete, so typing is decidable and normalization by evaluation is
    a function on terms.

    Source: Written here, following the type-checking function of
    Pierce, Types and Programming Languages, 2002, chapter 10, with the
    bidirectional reading of Pierce and Turner (Local Type Inference,
    TOPLAS 22(1), 2000), as `STLC/Checker.v` does. Here synthesis
    returns a derivation in `Type` with the type.

    System: STLC_NbE. Layer: algorithms.
    Dependencies: STLC.Syntax, STLC.Typing, STLC_NbE.Conversion,
    STLC_NbE.Normal, STLC_NbE.Semantics, STLC_NbE.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.STLC Require Import Syntax Typing.
From Loquat.STLC_NbE Require Import Conversion Normal Semantics Normalization.
Import ListNotations.

(** * Type equality *)

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality. Defined.

(** * Synthesis of derivations *)

Fixpoint find_mem (G : ctx) (x : nat) : option {A & mem G x A} :=
  match G, x with
  | [], _ => None
  | A :: G, 0 => Some (existT _ A (Here G A))
  | B :: G, S x =>
      match find_mem G x with
      | Some (existT _ A m) => Some (existT _ A (There G x A B m))
      | None => None
      end
  end.

(** A synthesized derivation at function type, or at [TBool]. *)
Definition as_arr {G t} (s : {T & der G t T}) :
  option {A & {B & der G t (TArr A B)}} :=
  match s with
  | existT _ T d =>
      match T return der G t T -> option {A & {B & der G t (TArr A B)}} with
      | TArr A B => fun d => Some (existT _ A (existT _ B d))
      | TBool => fun _ => None
      end d
  end.

Definition as_bool {G t} (s : {T & der G t T}) : option (der G t TBool) :=
  match s with
  | existT _ T d =>
      match T return der G t T -> option (der G t TBool) with
      | TBool => fun d => Some d
      | TArr _ _ => fun _ => None
      end d
  end.

(** [elab G t] synthesizes the type of [t] with a derivation. *)
Fixpoint elab (G : ctx) (t : tm) : option {A & der G t A} :=
  match t with
  | var x =>
      match find_mem G x with
      | Some (existT _ A m) => Some (existT _ A (D_var G x A m))
      | None => None
      end
  | lam A t =>
      match elab (A :: G) t with
      | Some (existT _ B d) => Some (existT _ (TArr A B) (D_lam G A B t d))
      | None => None
      end
  | app t u =>
      match option_map as_arr (elab G t), elab G u with
      | Some (Some (existT _ A (existT _ B d1))), Some (existT _ A' d2) =>
          match ty_eq_dec A' A with
          | left e => Some (existT _ B
              (D_app G A B t u d1 (eq_rect A' (der G u) d2 A e)))
          | right _ => None
          end
      | _, _ => None
      end
  | tru => Some (existT _ TBool (D_tru G))
  | fls => Some (existT _ TBool (D_fls G))
  | ite c t e =>
      match option_map as_bool (elab G c), elab G t, elab G e with
      | Some (Some dc), Some (existT _ A dt), Some (existT _ A' de) =>
          match ty_eq_dec A' A with
          | left eq => Some (existT _ A
              (D_ite G c t e A dc dt (eq_rect A' (der G e) de A eq)))
          | right _ => None
          end
      | _, _, _ => None
      end
  end.

Definition infer (G : ctx) (t : tm) : option ty :=
  option_map (fun s => projT1 s) (elab G t).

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

(** * Soundness and completeness *)

Theorem infer_sound G t A : infer G t = Some A -> has_type G t A.
Proof.
  unfold infer. destruct (elab G t) as [[B d]|]; simpl; [|discriminate].
  intros H. injection H as <-. now apply der_typed.
Qed.

Lemma find_mem_complete G : forall x A,
  nth_error G x = Some A -> exists m, find_mem G x = Some (existT _ A m).
Proof.
  induction G as [|B G IH]; intros [|x] A H; simpl in H; try discriminate.
  - injection H as <-. eexists. reflexivity.
  - destruct (IH x A H) as [m E]. simpl. rewrite E. eexists. reflexivity.
Qed.

Lemma elab_complete G t A :
  has_type G t A -> exists d, elab G t = Some (existT _ A d).
Proof.
  induction 1; simpl;
    repeat match goal with
           | H : exists _, _ |- _ => destruct H as [? H]; rewrite H
           end; simpl.
  - destruct (find_mem_complete _ _ _ H) as [m E]. rewrite E.
    eexists. reflexivity.
  - eexists. reflexivity.
  - destruct (ty_eq_dec A A); [eexists; reflexivity | contradiction].
  - eexists. reflexivity.
  - eexists. reflexivity.
  - destruct (ty_eq_dec A A); [eexists; reflexivity | contradiction].
Qed.

Theorem infer_complete G t A : has_type G t A -> infer G t = Some A.
Proof.
  intros H. destruct (elab_complete _ _ _ H) as [d E].
  unfold infer. now rewrite E.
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
Defined.

(** * Normalization as a function on terms *)

Definition norm (G : ctx) (t : tm) : option nf :=
  match elab G t with
  | Some (existT _ _ d) => Some (nbe d)
  | None => None
  end.

Example norm_beta :
  norm [] (app (lam TBool (ite (var 0) fls tru)) tru) = Some NFls.
Proof. reflexivity. Qed.

Example norm_eta :
  norm [TArr TBool TBool] (var 0) =
  Some (NLam TBool (NNe (NApp (NVar 1) (NNe (NVar 0))))).
Proof. reflexivity. Qed.

(** A typed term normalizes to an η-long β-normal form it converts
    to. *)
Theorem norm_correct G t A :
  has_type G t A ->
  exists n, norm G t = Some n /\ nf_ty G n A /\ conv G t (emb_nf n) A.
Proof.
  intros H. destruct (elab_complete _ _ _ H) as [d E].
  unfold norm. rewrite E. exists (nbe d). split; [reflexivity |].
  apply nbe_sound.
Qed.
