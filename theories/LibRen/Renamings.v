(** Renamings of de Bruijn indices, whatever the terms: the lifting of
    a renaming under one binder, the fact that it depends only on the
    renaming's values, its laws of composition, and the renaming that
    opens a gap at an index. The non-dependent systems with unscoped de
    Bruijn terms lift their renamings with it and prove their renamings
    extensional from it; Linear and Graded weaken at an index with the
    gap.

    Source: Written here, following the σ-calculus operations of Abadi,
    Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991, the
    authors' version of 31 May 1991, §3.1, p. 11: the lifting
    [1 · (s ∘ ↑)] of its rule Abs, here of a renaming, a function on
    indices, and its laws of composition, instances of rule Clos), the
    definition and lemma the copies in nine systems' [Syntax.v] stated
    until 2026-10-20, the gap at an index that [Linear/Syntax.v] and
    [Graded/UsageSubst.v] stated until 2026-10-20, and the laws of
    composition that six systems' [Sigma.v], C1b's and C1c's
    [SyntaxLaws.v] and [Session/RenamingSteps.v] stated until
    2026-10-21.

    System: LibRen. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import Arith Lia.

(** Lift a renaming under one binder. *)
Definition up_ren (xi : nat -> nat) (x : nat) : nat :=
  match x with
  | 0 => 0
  | S n => S (xi n)
  end.

(** Lifting preserves pointwise equality, which avoids the functional
    extensionality axiom. *)
Lemma up_ren_ext xi zeta :
  (forall x, xi x = zeta x) -> forall x, up_ren xi x = up_ren zeta x.
Proof. intros H [|n]; simpl; congruence. Qed.

(** Lifting commutes with composition, pointwise and as stated. *)
Lemma up_ren_ren xi zeta rho :
  (forall x, xi (zeta x) = rho x) ->
  forall x, up_ren xi (up_ren zeta x) = up_ren rho x.
Proof. intros H [|n]; simpl; congruence. Qed.

Lemma up_ren_comp xi zeta x :
  up_ren xi (up_ren zeta x) = up_ren (fun y => xi (zeta y)) x.
Proof. destruct x; reflexivity. Qed.

(** [shift_at k] opens a gap at index [k]: indices below [k] stay, the
    others move up by one. *)
Definition shift_at (k x : nat) : nat := if x <? k then x else S x.

Lemma up_ren_shift_at k x : up_ren (shift_at k) x = shift_at (S k) x.
Proof.
  destruct x as [|x]; [reflexivity |]. unfold shift_at; simpl up_ren.
  destruct (Nat.ltb_spec x k), (Nat.ltb_spec (S x) (S k)); lia.
Qed.
