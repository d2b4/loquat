(** Canonicity of System T: every closed term of type [TNat] evaluates
    to exactly one numeral.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002: canonicity is derived from normalization (chapter
    12) and the canonical-forms lemma (lemma 9.3.4), as in
    `STLC/Canonicity.v`.

    System: SystemT. Layer: semantic metatheory.
    Dependencies: SystemT.Syntax, SystemT.Typing, SystemT.Safety,
    SystemT.Determinism, SystemT.Normalization, LibSteps.Steps, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.LibSteps Require Import Steps.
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

(** A term reduces to at most one value (LibSteps), so the numeral
    of [canonicity] is unique. *)
Corollary canonicity_unique t m n :
  steps t (numeral m) -> steps t (numeral n) -> m = n.
Proof.
  intros Hm Hn. apply numeral_injective.
  exact (steps_value_unique value step_deterministic value_no_step _ _ _
    Hm (numeral_value m) Hn (numeral_value n)).
Qed.

Example canonicity_example :
  steps (app (app plus (numeral 2)) (numeral 1)) (numeral 3).
Proof.
  unfold plus.
  repeat (econstructor 2; [solve [eauto 10 using step, value] | cbn]).
  constructor.
Qed.
