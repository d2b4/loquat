(** The sorts of the MLTT core: one universe.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/BasicAst.v at commit 9ca549d.

    System: LibLogRel. Layer: syntax.
    Dependencies: Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

Inductive sort : Set :=
  | set : sort.

Definition sort_of_product (s s' : sort) := set.
