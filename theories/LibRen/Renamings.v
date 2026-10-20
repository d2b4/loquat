(** Renamings of de Bruijn indices, whatever the terms: the lifting of
    a renaming under one binder, and the fact that it depends only on
    the renaming's values. The non-dependent systems with unscoped de
    Bruijn terms lift their renamings with it and prove their
    renamings extensional from it.

    Source: Written here, following the σ-calculus operations of Abadi,
    Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991), the
    definition and lemma the copies in nine systems' [Syntax.v] stated
    until 2026-10-20.

    System: LibRen. Layer: syntax.
    Dependencies: Stdlib.

    License: MIT. *)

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
