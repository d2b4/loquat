(** Call-by-value reduction and type safety for the intrinsically typed
    simply typed λ-calculus with booleans. Reduction relates terms of
    one type, so preservation holds by construction; progress is proved.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, figures 8-1 and 9-1 and theorem 9.3.5, as
    `STLC/Typing.v` and `STLC/Safety.v` do, with preservation by
    construction as in Altenkirch and Reus (CSL 1999).

    System: STLC_Intrinsic. Layer: syntactic metatheory.
    Dependencies: STLC_Intrinsic.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.STLC_Intrinsic Require Import Syntax.
Import ListNotations.

(** * Values and reduction *)

Inductive value {G} : forall {A}, tm G A -> Prop :=
| v_lam A B (t : tm (A :: G) B) : value (lam t)
| v_tru : value tru
| v_fls : value fls.

(** [step t t'] relates two terms of the same context and type: the
    type of [step] is the statement of preservation. *)
Inductive step {G} : forall {A}, tm G A -> tm G A -> Prop :=
| S_beta A B (t : tm (A :: G) B) (v : tm G A) :
    value v ->
    step (app (lam t) v) (subst1 v t)
| S_app1 A B (t t' : tm G (TArr A B)) (u : tm G A) :
    step t t' ->
    step (app t u) (app t' u)
| S_app2 A B (v : tm G (TArr A B)) (u u' : tm G A) :
    value v ->
    step u u' ->
    step (app v u) (app v u')
| S_ite_tru A (t e : tm G A) :
    step (ite tru t e) t
| S_ite_fls A (t e : tm G A) :
    step (ite fls t e) e
| S_ite A (c c' : tm G TBool) (t e : tm G A) :
    step c c' ->
    step (ite c t e) (ite c' t e).

(** Reflexive-transitive closure of [step]. *)
Definition steps {G A} : tm G A -> tm G A -> Prop :=
  clos_refl_trans_1n (tm G A) step.

Example neg_tru_steps : steps (app neg tru) fls.
Proof.
  econstructor 2; [apply S_beta; constructor | cbn].
  econstructor 2; [apply S_ite_tru |].
  constructor.
Qed.

(** * Canonical forms *)

(** The values at each type, read off the type: an induction on the
    value, with no inversion on the indexed term. *)
Definition canonical {G} (A : ty) : tm G A -> Prop :=
  match A with
  | TBool => fun v => v = tru \/ v = fls
  | TArr A B => fun v => exists t : tm (A :: G) B, v = lam t
  end.

Lemma canonical_forms G A (v : tm G A) : value v -> canonical A v.
Proof. destruct 1; simpl; eauto. Qed.

(** * Progress *)

Lemma progress_ctx G A (t : tm G A) :
  G = [] -> value t \/ exists t', step t t'.
Proof.
  induction t as [G A x | G A B t _ | G A B t IHt u IHu | G | G
                 | G A c IHc t _ e _]; intros HG.
  - subst. destruct x.
  - left. constructor.
  - right. destruct (IHt HG) as [Ht | [t' Ht]].
    + destruct (canonical_forms _ _ _ Ht) as [t0 ->].
      destruct (IHu HG) as [Hu | [u' Hu]].
      * eexists. apply S_beta, Hu.
      * eexists. apply S_app2; [constructor | exact Hu].
    + eexists. apply S_app1, Ht.
  - left. constructor.
  - left. constructor.
  - right. destruct (IHc HG) as [Hc | [c' Hc]].
    + destruct (canonical_forms _ _ _ Hc) as [-> | ->].
      * eexists. apply S_ite_tru.
      * eexists. apply S_ite_fls.
    + eexists. apply S_ite, Hc.
Qed.

Theorem progress A (t : tm [] A) : value t \/ exists t', step t t'.
Proof. now apply progress_ctx. Qed.

(** * Type safety *)

(** A closed term never reaches a stuck state. Its reducts keep its type
    by the type of [steps], so only progress is needed. *)
Theorem type_safety A (t t' : tm [] A) :
  steps t t' -> value t' \/ exists t'', step t' t''.
Proof. intros _. apply progress. Qed.
