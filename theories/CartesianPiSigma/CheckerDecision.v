(** Decision of the judgments of C1c under cofibration hypotheses, for
    the fragment of Checker.v: well-formedness of contexts and of
    types, typing at a type, and typability with a principal type, by
    the checker of Checker.v, whose results carry their typings.

    Source: Written here, following C1b's [CheckerDecision.v]
    (CartesianPaths), for the rules of [Typing.v], which follow Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §§2.4–2.10 and 2.13.
    Departure from C1b: typing is decided for the terms of the fragment,
    whose [λ], pairs, [abort] and systems stand in checking positions,
    since C1c's [λ] and pairs carry no types; and it needs no
    well-formed type in advance, since a typed term's type is well
    formed (Presupposition.v).

    System: CartesianPiSigma. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPiSigma Require Export Checker.
From Loquat.CartesianPiSigma Require Import Presupposition.
Import ListNotations.

(** * Contexts *)

(** Every type of the context is in the fragment. *)
Fixpoint bidir_ctx (Gamma : list ty) : bool :=
  match Gamma with
  | [] => true
  | A :: Gamma => bidir_ctx Gamma && bidir_ty A
  end.

Lemma wf_ctx_cons_inv phi Gamma A :
  wf_ctx phi (A :: Gamma) -> wf_ctx phi Gamma /\ wf_ty phi Gamma A.
Proof. intros H; inversion H; subst; auto. Qed.

Theorem wf_ctx_dec phi Gamma :
  bidir_ctx Gamma = true -> {wf_ctx phi Gamma} + {~ wf_ctx phi Gamma}.
Proof.
  induction Gamma as [| A Gamma IH]; cbn; intros H; [left; apply C_nil |].
  destruct (IH (andb_l H)) as [HG' | N];
    [| right; intros H'; exact (N (proj1 (wf_ctx_cons_inv _ _ _ H')))].
  destruct (form A (andb_r H) phi Gamma HG') as [HA' | N]; [left; now apply C_cons |].
  right; intros H'; exact (N (proj2 (wf_ctx_cons_inv _ _ _ H'))).
Defined. (* computes: a decider, run by reduction *)

(** * Types and terms *)

Theorem wf_ty_dec phi Gamma A :
  bidir_ctx Gamma = true -> bidir_ty A = true -> {wf_ty phi Gamma A} + {~ wf_ty phi Gamma A}.
Proof.
  intros HG HA; destruct (wf_ctx_dec phi Gamma HG) as [HG' | N];
    [exact (form A HA phi Gamma HG') | right; intros H; exact (N (wf_ty_wf_ctx _ _ _ H))].
Defined. (* computes: a decider, run by reduction *)

Theorem has_ty_dec phi Gamma t A :
  bidir_ctx Gamma = true -> bidir_ty A = true -> bidir t true = true ->
  {has_ty phi Gamma t A} + {~ has_ty phi Gamma t A}.
Proof.
  intros HG HA Ht; destruct (wf_ctx_dec phi Gamma HG) as [HG' | N];
    [| right; intros H; exact (N (has_ty_wf_ctx _ _ _ _ H))].
  destruct (form A HA phi Gamma HG') as [HA' | N];
    [exact (tc t true Ht phi Gamma A HG' HA') | right; intros H; exact (N (has_ty_wf_ty _ _ _ _ H))].
Defined. (* a decider, but stuck by reduction on opaque proofs: docs/experiments/decider-timing.md *)

Theorem infer_dec phi Gamma t :
  bidir_ctx Gamma = true -> bidir t false = true ->
  {T | principal phi Gamma t T} + {forall X, ~ has_ty phi Gamma t X}.
Proof.
  intros HG Ht; destruct (wf_ctx_dec phi Gamma HG) as [HG' | N];
    [exact (tc t false Ht phi Gamma HG') | right; intros X H; exact (N (has_ty_wf_ctx _ _ _ _ H))].
Defined. (* computes: a decider, run by reduction *)

Corollary typable_dec phi Gamma t :
  bidir_ctx Gamma = true -> bidir t false = true ->
  {exists A, has_ty phi Gamma t A} + {~ exists A, has_ty phi Gamma t A}.
Proof.
  intros HG Ht; destruct (infer_dec phi Gamma t HG Ht) as [[T [HT _]] | N];
    [left; now exists T | right; intros [A H]; exact (N _ H)].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** A β-redex is outside the fragment, since its [λ] is the head of
    an application; a [λ] as the argument of a variable is inside. *)
Example bidir_redex : bidir (app (lam (var 0)) ttrue) false = false.
Proof. reflexivity. Qed.

Example bidir_app_var : bidir (app (var 0) (lam (var 0))) false = true.
Proof. reflexivity. Qed.

(** A variable of the empty context has no type. *)
Example infer_var_empty :
  match infer_dec [] [] (var 0) eq_refl eq_refl with
  | inleft _ => False
  | inright _ => True
  end.
Proof. exact I. Qed.

(** A path abstraction infers its type from its body. *)
Example infer_plam_true :
  match infer_dec [] [] (plam ttrue) eq_refl eq_refl with
  | inleft (exist _ T _) => T = TPath TBool ttrue ttrue
  | inright _ => False
  end.
Proof. reflexivity. Qed.
