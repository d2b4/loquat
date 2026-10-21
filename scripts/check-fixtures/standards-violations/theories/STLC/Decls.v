(** A fixture file.

    Source: Written here.

    System: STLC. Layer: specification.
    Dependencies: Stdlib.

    License: MIT. *)

Lemma dup_a : True.
Proof. exact I. Qed.

Module M.
  Lemma inner : True.
  Proof. exact I. Qed.
End M.

Module Type MT.
  Lemma inner : True.
End MT.

Module N := M.

Section S.
  Lemma sec_lemma : True.
  Proof. exact I. Qed.
End S.

(* A comment on lines of its own:
Lemma commented : True.
*)

Lemma listed_dup : True.
Proof. exact I. Qed.

Program Definition prog_dup := 0.
Equations? eq_dup : nat := eq_dup := 0.
Derive Inversion foo_inv with (le 0 0).
