(** Decision of the judgments of C3 under cofibration hypotheses, for
    the plain terms, types and contexts of Checker.v's fragment:
    well-formedness of contexts and of types, typing at a type, and
    typability with a principal type, by the checker of Checker.v,
    whose results carry their typings. Part (d8c) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's [CheckerDecision.v]
    (CartesianGlue), with an example at the circle, which follows
    C1c's [CheckerDecision.v] (CartesianPiSigma), for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. Departures from C1c: the fragment depends on the
    hypotheses, and contexts, types and terms are plain (Plain.v), as
    the decision of equality the checker uses asks.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Checker, CartesianCircle.Presupposition,
    CartesianCircle.Plain, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianCircle Require Export Checker.
From Loquat.CartesianCircle Require Import Presupposition Plain.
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

Lemma plain_ctx_tl A Gamma : plain_ctx (A :: Gamma) -> plain_ctx Gamma.
Proof. intros H; inversion H; assumption. Qed.

Lemma plain_ctx_hd A Gamma : plain_ctx (A :: Gamma) -> plain_ty A.
Proof. intros H; inversion H; assumption. Qed.

Theorem wf_ctx_dec phi Gamma :
  bidir_ctx phi Gamma = true -> plain_ctx Gamma -> {wf_ctx phi Gamma} + {~ wf_ctx phi Gamma}.
Proof.
  induction Gamma as [| A Gamma IH]; cbn; intros H PG; [left; apply C_nil |].
  destruct (IH (andb_l H) (plain_ctx_tl _ _ PG)) as [HG' | N];
    [| right; intros H'; exact (N (proj1 (wf_ctx_cons_inv _ _ _ H')))].
  destruct (form phi A (andb_r H) (plain_ctx_hd _ _ PG) Gamma HG' (plain_ctx_tl _ _ PG))
    as [HA' | N]; [left; now apply C_cons |].
  right; intros H'; exact (N (proj2 (wf_ctx_cons_inv _ _ _ H'))).
Defined. (* computes: a decider, run by reduction *)

(** * Types and terms *)

Theorem wf_ty_dec phi Gamma A :
  bidir_ctx phi Gamma = true -> plain_ctx Gamma -> bidir_ty phi A = true -> plain_ty A ->
  {wf_ty phi Gamma A} + {~ wf_ty phi Gamma A}.
Proof.
  intros HG PG HA PA; destruct (wf_ctx_dec phi Gamma HG PG) as [HG' | N];
    [exact (form phi A HA PA Gamma HG' PG) | right; intros H; exact (N (wf_ty_wf_ctx _ _ _ H))].
Defined. (* computes: a decider, run by reduction *)

Theorem has_ty_dec phi Gamma t A :
  bidir_ctx phi Gamma = true -> plain_ctx Gamma -> bidir_ty phi A = true -> plain_ty A ->
  bidir phi t true = true -> plain_tm t ->
  {has_ty phi Gamma t A} + {~ has_ty phi Gamma t A}.
Proof.
  intros HG PG HA PA Ht Pt; destruct (wf_ctx_dec phi Gamma HG PG) as [HG' | N];
    [| right; intros H; exact (N (has_ty_wf_ctx _ _ _ _ H))].
  destruct (form phi A HA PA Gamma HG' PG) as [HA' | N];
    [exact (tc phi t true Ht Pt Gamma A HG' PG HA' PA)
    | right; intros H; exact (N (has_ty_wf_ty _ _ _ _ H))].
Defined. (* computes: a decider, run by reduction *)

Theorem infer_dec phi Gamma t :
  bidir_ctx phi Gamma = true -> plain_ctx Gamma -> bidir phi t false = true -> plain_tm t ->
  {T | principal phi Gamma t T /\ plain_ty T} + {forall X, ~ has_ty phi Gamma t X}.
Proof.
  intros HG PG Ht Pt; destruct (wf_ctx_dec phi Gamma HG PG) as [HG' | N];
    [exact (tc phi t false Ht Pt Gamma HG' PG)
    | right; intros X H; exact (N (has_ty_wf_ctx _ _ _ _ H))].
Defined. (* computes: a decider, run by reduction *)

Corollary typable_dec phi Gamma t :
  bidir_ctx phi Gamma = true -> plain_ctx Gamma -> bidir phi t false = true -> plain_tm t ->
  {exists A, has_ty phi Gamma t A} + {~ exists A, has_ty phi Gamma t A}.
Proof.
  intros HG PG Ht Pt; destruct (infer_dec phi Gamma t HG PG Ht Pt) as [[T [[HT _] _]] | N];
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
  match infer_dec [] [] (var 0) eq_refl (Forall_nil _) eq_refl I with
  | inleft _ => False
  | inright _ => True
  end.
Proof. exact I. Qed.

(** A path abstraction infers its type from its body. *)
Example infer_plam_true :
  match infer_dec [] [] (plam ttrue) eq_refl (Forall_nil _) eq_refl I with
  | inleft (exist _ T _) => T = TPath TBool ttrue ttrue
  | inright _ => False
  end.
Proof. reflexivity. Qed.

(** [loop] at a dimension infers the circle. *)
Example infer_loop :
  match infer_dec [] [] (tloop (dvar 0)) eq_refl (Forall_nil _) eq_refl I with
  | inleft (exist _ T _) => T = TS1
  | inright _ => False
  end.
Proof. reflexivity. Qed.
