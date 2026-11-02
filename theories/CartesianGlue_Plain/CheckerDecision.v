(** Decision of the judgments of C2-Plain under cofibration hypotheses,
    for the terms, types and contexts of Checker.v's fragment:
    well-formedness of contexts and of types, typing at a type, and
    typability with a principal type, by the checker of Checker.v,
    whose results carry their typings. Part (b3) of C2-Plain's Dec
    beyond the experiments.

    Source: Written here, following C2's CheckerDecision.v
    (CartesianGlue), for the fragment's rules.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Checker, CartesianGlue_Plain.Typing,
    CartesianGlue_Plain.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianGlue_Plain Require Export Checker.
From Loquat.CartesianGlue_Plain Require Import Typing Presupposition.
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

Theorem wf_ctx_dec phi Gamma :
  bidir_ctx phi Gamma = true -> {wf_ctx phi Gamma} + {~ wf_ctx phi Gamma}.
Proof.
  induction Gamma as [| A Gamma IH]; cbn; intros H; [left; apply C_nil |].
  destruct (IH (andb_l H)) as [HG' | N];
    [| right; intros H'; exact (N (proj1 (wf_ctx_cons_inv _ _ _ H')))].
  destruct (form phi A (andb_r H) Gamma HG') as [HA' | N]; [left; now apply C_cons |].
  right; intros H'; exact (N (proj2 (wf_ctx_cons_inv _ _ _ H'))).
Defined. (* computes: a decider, run by reduction *)

(** * Types and terms *)

Theorem wf_ty_dec phi Gamma A :
  bidir_ctx phi Gamma = true -> bidir_ty phi A = true ->
  {wf_ty phi Gamma A} + {~ wf_ty phi Gamma A}.
Proof.
  intros HG HA; destruct (wf_ctx_dec phi Gamma HG) as [HG' | N];
    [exact (form phi A HA Gamma HG') | right; intros H; exact (N (wf_ty_wf_ctx _ _ _ H))].
Defined. (* computes: a decider, run by reduction *)

Theorem has_ty_dec phi Gamma t A :
  bidir_ctx phi Gamma = true -> bidir_ty phi A = true -> bidir phi t true = true ->
  {has_ty phi Gamma t A} + {~ has_ty phi Gamma t A}.
Proof.
  intros HG HA Ht; destruct (wf_ctx_dec phi Gamma HG) as [HG' | N];
    [| right; intros H; exact (N (has_ty_wf_ctx _ _ _ _ H))].
  destruct (form phi A HA Gamma HG') as [HA' | N];
    [exact (tc phi t true Ht Gamma A HG' HA')
    | right; intros H; exact (N (has_ty_wf_ty _ _ _ _ H))].
Defined. (* computes: a decider, run by reduction *)

Theorem infer_dec phi Gamma t :
  bidir_ctx phi Gamma = true -> bidir phi t false = true ->
  {T | principal phi Gamma t T} + {forall X, ~ has_ty phi Gamma t X}.
Proof.
  intros HG Ht; destruct (wf_ctx_dec phi Gamma HG) as [HG' | N];
    [exact (tc phi t false Ht Gamma HG')
    | right; intros X H; exact (N (has_ty_wf_ctx _ _ _ _ H))].
Defined. (* computes: a decider, run by reduction *)

Corollary typable_dec phi Gamma t :
  bidir_ctx phi Gamma = true -> bidir phi t false = true ->
  {exists A, has_ty phi Gamma t A} + {~ exists A, has_ty phi Gamma t A}.
Proof.
  intros HG Ht; destruct (infer_dec phi Gamma t HG Ht) as [[T [HT _]] | N];
    [left; now exists T | right; intros [A H]; exact (N _ H)].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** A [glue] along [i = 0] is in the fragment under no hypotheses, and
    out of it under [i = 0], where it reduces to its partial element. *)
Example bidir_glue :
  bidir [] (glue (ceq (dvar 0) d0) ttrue ttrue) true = true.
Proof. reflexivity. Qed.

Example bidir_glue_face :
  bidir [ceq (dvar 0) d0] (glue (ceq (dvar 0) d0) ttrue ttrue) true = false.
Proof. reflexivity. Qed.

(** A variable of the empty context has no type. *)
Example infer_var_empty :
  match infer_dec [] [] (var 0) eq_refl eq_refl with
  | inleft _ => False
  | inright _ => True
  end.
Proof. exact I. Qed.

(** [true] infers [bool]. *)
Example infer_true :
  match infer_dec [] [] ttrue eq_refl eq_refl with
  | inleft (exist _ T _) => T = TBool
  | inright _ => False
  end.
Proof. reflexivity. Qed.

(** A λ, which no rule of C2-Plain types, is refuted. *)
Example infer_lam_none :
  match infer_dec [] [] (lam ttrue) eq_refl eq_refl with
  | inleft _ => False
  | inright _ => True
  end.
Proof. exact I. Qed.
