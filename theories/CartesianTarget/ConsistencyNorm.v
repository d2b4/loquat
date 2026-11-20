(** Normalization of C5 below a bound, for C5's consistency (part (c3)
    of docs/plans/c5-cons.md): [norm] of a term below [k], at a type
    below [k], in a context of types below [k], writes a term below [k]
    ([norm_nb]); at [k = 0], a term with no free dimension name, at a
    type with none, in a context of types with none, normalizes to a
    term with none ([norm_dfree]). The environment of a context, each
    variable reflected at its type, is below [k] when the context's
    types are ([enb_env]); the rest is ConsistencyEval.v's [nb_all] at
    the identity stage.

    Source: Written here, following C5's Evaluation.v, whose [norm] and
    [env] it takes.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import SyntaxLaws Evaluation ConsistencyNames
  ConsistencyBound ConsistencyReadings ConsistencyEvalElim ConsistencyEval.

(** * The environment of a context *)

(** A context's environment, whose variable [j] is [var (ξ j)]
    reflected at its type, is below [k] when the context's types are. *)
Lemma enb_env n k Gamma : forall xi, (forall A, In A Gamma -> ty_nb k A) -> enb k (env n Gamma xi).
Proof.
  destruct (nb_all n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hre & _).
  induction Gamma as [| A Gamma IH]; intros xi h; simpl.
  - intros j; apply vnb_const; reflexivity.
  - assert (hr : enb k (env n Gamma (fun j => xi (S j))))
      by (apply IH; intros B hB; apply h, in_cons, hB).
    apply enb_econs; [| exact hr].
    intros k' s hs; unfold vreflect; apply Hre; [| exact (enb_venv k k' _ s hr hs) | reflexivity].
    apply (ty_nb_dcomp k); [rewrite ty_dsubst_id; apply h, in_eq | exact hs].
Qed.

(** * Normalization *)

Theorem norm_nb n k Gamma A t v :
  (forall B, In B Gamma -> ty_nb k B) -> ty_nb k A -> tm_nb k t -> norm n Gamma A t = Some v ->
  tm_nb k v.
Proof.
  destruct (nb_all n) as (Hev & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & Hrb & _ & _).
  intros hG hA ht; unfold norm; pose proof (enb_env n k Gamma (fun j => j) hG) as hr.
  apply Hrb; [rewrite ty_dsubst_id; exact hA | exact hr |].
  apply Hev; [exact hr | rewrite tm_dsubst_id; exact ht].
Qed.

(** A term with no free name, at a type with none, in a context of
    types with none, normalizes to a term with none. *)
Corollary norm_dfree n Gamma A t v :
  (forall B, In B Gamma -> ty_dfree B) -> ty_dfree A -> tm_dfree t -> norm n Gamma A t = Some v ->
  tm_dfree v.
Proof.
  intros hG hA ht hv; apply tm_nb_dfree; refine (norm_nb n 0 Gamma A t v _ _ _ hv).
  - intros B hB; apply ty_nb_dfree, hG, hB.
  - apply ty_nb_dfree, hA.
  - apply tm_nb_dfree, ht.
Qed.
