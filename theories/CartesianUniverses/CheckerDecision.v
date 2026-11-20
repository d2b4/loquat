(** Decision of the judgments of C4 under cofibration hypotheses, for
    the terms, types and contexts of Checker.v's fragment:
    well-formedness of contexts and of types, typing at a type, and
    typability, with the closure of a principal type, by the checker of
    Checker.v, run at a context's closures ([ctx_clo], CheckerCtx.v),
    whose results carry their typings. A context is decided type by
    type, each formed at the closures of the context before it. Part
    (e3e2) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerDecision.v
    (CartesianCircle), for the checker on closures: inference returns
    a closure related to a principal type, not the type.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition CheckerCtx CheckerCtxCof CheckerCases
  CheckerConvFaces CheckerSyn.
From Loquat.CartesianUniverses Require Export Checker.
Import ListNotations.

(** * Contexts *)

(** Every type of the context is in the fragment. *)
Fixpoint bidir_ctx (phi : list cof) (Gamma : list ty) : bool :=
  match Gamma with
  | [] => true
  | A :: Gamma => bidir_ctx phi Gamma && bidir_ty phi A
  end.

Lemma wf_ctx_cons_inv phi Gamma A :
  wf_ctx phi (A :: Gamma) -> wf_ctx phi Gamma /\ wf_ty phi Gamma A.
Proof. intros H; inversion H; subst; auto. Qed.

(** The empty context is related to no closures. *)
Lemma ctx_of_nil phi : ctx_of phi [] [].
Proof.
  split; [apply C_nil |]; split; [reflexivity | split; [constructor |]].
  apply Forall_forall; intros F _; unfold crel_ctx_face; destruct (Loquat.CartesianInterval.Unify.solve dvar F); exact I.
Qed.

(** A context of the fragment is related to its closures, or is not
    well formed. *)
Definition ctx_dec phi Gamma :
  bidir_ctx phi Gamma = true -> {ctx_of phi (ctx_clo Gamma) Gamma} + {~ wf_ctx phi Gamma}.
Proof.
  induction Gamma as [| A Gamma IH]; cbn; intros H; [left; apply ctx_of_nil |].
  destruct (IH (andb_l H)) as [HG | N];
    [| right; intros H'; exact (N (proj1 (wf_ctx_cons_inv _ _ _ H')))].
  destruct (form phi A (andb_r H) (ctx_clo Gamma) (ex_intro _ Gamma HG)) as [HA | N];
    [left; exact (ctx_of_cons _ _ _ _ HG (HA _ HG)) |].
  right; intros H'; exact (N _ HG (proj2 (wf_ctx_cons_inv _ _ _ H'))).
Defined. (* computes: a decider, run by reduction *)

Theorem wf_ctx_dec phi Gamma :
  bidir_ctx phi Gamma = true -> {wf_ctx phi Gamma} + {~ wf_ctx phi Gamma}.
Proof.
  intros H; destruct (ctx_dec phi Gamma H) as [HG | N]; [left; exact (proj1 HG) | right; exact N].
Defined. (* computes: a decider, run by reduction *)

(** * Types and terms *)

Theorem wf_ty_dec phi Gamma A :
  bidir_ctx phi Gamma = true -> bidir_ty phi A = true ->
  {wf_ty phi Gamma A} + {~ wf_ty phi Gamma A}.
Proof.
  intros HG HA; destruct (ctx_dec phi Gamma HG) as [HG' | N];
    [| right; intros H; exact (N (wf_ty_wf_ctx _ _ _ H))].
  destruct (form phi A HA (ctx_clo Gamma) (ex_intro _ Gamma HG')) as [W | N];
    [left; exact (W _ HG') | right; exact (N _ HG')].
Defined. (* computes: a decider, run by reduction *)

Theorem has_ty_dec phi Gamma t A :
  bidir_ctx phi Gamma = true -> bidir_ty phi A = true -> bidir phi t true = true ->
  {has_ty phi Gamma t A} + {~ has_ty phi Gamma t A}.
Proof.
  intros HG HA Ht; destruct (ctx_dec phi Gamma HG) as [HG' | N];
    [| right; intros H; exact (N (has_ty_wf_ctx _ _ _ _ H))].
  destruct (form phi A HA (ctx_clo Gamma) (ex_intro _ Gamma HG')) as [W | N];
    [| right; intros H; exact (N _ HG' (has_ty_wf_ty _ _ _ _ H))].
  pose proof (ty_of_syn _ _ _ _ HG' (W _ HG')) as HC.
  destruct (tc phi t true Ht (ctx_clo Gamma) (syn_clo (ctx_clo Gamma) A) (ex_intro _ Gamma (ex_intro _ A (conj HG' HC))))
    as [Y | N]; [left; exact (Y _ _ HG' HC) | right; exact (N _ _ HG' HC)].
Defined. (* a decider, but stuck by reduction on opaque proofs: docs/experiments/decider-timing.md *)

(** A term of the fragment infers a closure related to a principal type,
    or has no type. *)
Theorem infer_dec phi Gamma t :
  bidir_ctx phi Gamma = true -> bidir phi t false = true ->
  {C | exists T, principal phi Gamma t T /\ crel_ty_cof phi Gamma T C} + {forall X, ~ has_ty phi Gamma t X}.
Proof.
  intros HG Ht; destruct (ctx_dec phi Gamma HG) as [HG' | N];
    [| right; intros X H; exact (N (has_ty_wf_ctx _ _ _ _ H))].
  destruct (tc phi t false Ht (ctx_clo Gamma) (ex_intro _ Gamma HG')) as [[C HC] | N];
    [left; exists C; exact (HC _ HG') | right; exact (N _ HG')].
Defined. (* computes: a decider, run by reduction *)

Corollary typable_dec phi Gamma t :
  bidir_ctx phi Gamma = true -> bidir phi t false = true ->
  {exists A, has_ty phi Gamma t A} + {~ exists A, has_ty phi Gamma t A}.
Proof.
  intros HG Ht; destruct (infer_dec phi Gamma t HG Ht) as [[C HC] | N];
    [left; destruct HC as (T & [HT _] & _); now exists T | right; intros [A H]; exact (N _ H)].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** A context with a type out of the fragment is out of it. *)
Example bidir_ctx_el : bidir_ctx [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] [TEl (var 0); TU 0] = false.
Proof. vm_compute; reflexivity. Qed.

(** A variable of the empty context has no type. *)
Example infer_var_empty : if infer_dec [] [] (var 0) eq_refl eq_refl then False else True.
Proof. exact I. Qed.

(** A variable of a context of one boolean infers a closure. *)
Example infer_var_bool : if infer_dec [] [TBool] (var 0) eq_refl eq_refl then True else False.
Proof. exact I. Qed.

(** Π types and contexts of them are formed by reduction. *)
Example wf_ty_pi : if wf_ty_dec [] [] (TPi TBool TBool) eq_refl eq_refl then True else False.
Proof. exact I. Qed.

Example wf_ctx_pi : if wf_ctx_dec [] [TPi TBool TS1; TBool] eq_refl then True else False.
Proof. exact I. Qed.
