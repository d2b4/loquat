(** Canonicity of System T: every closed term of type [TNat] evaluates
    to exactly one numeral.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002: canonicity is derived from normalization (chapter
    12) and the canonical-forms lemma (lemma 9.3.4), as in
    `STLC/Canonicity.v`.

    System: SystemT. Layer: semantic metatheory.
    Dependencies: SystemT.Syntax, SystemT.Typing, SystemT.Safety,
    SystemT.Determinism, SystemT.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.SystemT Require Import
  Syntax Typing Safety Determinism Normalization.
Import ListNotations.

(** * Numerals *)

(** The numeral for [n]: [n] applications of [suc] to [zro]. *)
Fixpoint numeral (n : nat) : tm :=
  match n with
  | 0 => zro
  | S n => suc (numeral n)
  end.

Lemma numeral_value n : value (numeral n).
Proof. induction n; simpl; constructor; assumption. Qed.

(** The closed values of type [TNat] are the numerals. *)
Lemma value_nat_numeral v :
  value v -> has_type [] v TNat -> exists n, v = numeral n.
Proof.
  induction 1 as [| | | | | v Hv IH]; intros Ht; inversion Ht; subst.
  - now exists 0.
  - destruct (IH ltac:(assumption)) as [n ->]. now exists (S n).
Qed.

Lemma numeral_injective m n : numeral m = numeral n -> m = n.
Proof.
  revert n; induction m as [|m IH]; intros [|n] H; simpl in *;
    try discriminate; [reflexivity |].
  injection H as H. f_equal. apply IH, H.
Qed.

(** * Canonicity *)

Theorem canonicity t : has_type [] t TNat -> exists n, steps t (numeral n).
Proof.
  intros Ht. destruct (normalization _ _ Ht) as [v [Hs Hv]].
  destruct (value_nat_numeral v Hv) as [n ->];
    [eauto using steps_preservation |].
  eauto.
Qed.

(** A term reduces to at most one value, so the numeral of [canonicity]
    is unique. *)
Lemma steps_value_unique t v1 v2 :
  steps t v1 -> value v1 -> steps t v2 -> value v2 -> v1 = v2.
Proof.
  intros H1 Hv1. revert v2. induction H1 as [t | t t' u Hs H1 IH];
    intros v2 H2 Hv2; inversion H2 as [| y ? Hy Hy']; subst; auto.
  - exfalso. exact (value_no_step _ Hv1 _ Hy).
  - exfalso. exact (value_no_step _ Hv2 _ Hs).
  - apply IH; auto. rewrite (step_deterministic _ _ _ Hs Hy). exact Hy'.
Qed.

Corollary canonicity_unique t m n :
  steps t (numeral m) -> steps t (numeral n) -> m = n.
Proof.
  intros Hm Hn. apply numeral_injective.
  eauto using steps_value_unique, numeral_value.
Qed.

Example canonicity_example :
  steps (app (app plus (numeral 2)) (numeral 1)) (numeral 3).
Proof.
  unfold plus.
  repeat (econstructor 2; [solve [eauto 10 using step, value] | cbn]).
  constructor.
Qed.
