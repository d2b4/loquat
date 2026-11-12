(** The decoding of a lift in C5's completeness model: the lift of a
    code of a universe decodes to what the code decodes to (Typing.v's
    [TE_El_lift]; NbeSemJudg.v states the judgments). A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeSemElLift.v
    (CartesianUniverses), whose header gives the argument.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeSemEl NbePerLift.
Import ListNotations.

(** * The decoding of a lift *)

(** The lift of a code decodes to what a code equal to it decodes to. *)
Lemma csem_el_lift_eq phi Gamma a a' l : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_ty_eq phi Gamma (TEl (clift a)) (TEl a').
Proof.
  intros H; split; [exact (proj1 (proj1 H)) |]; exists l.
  intros delta tau rho tau' rho' Hs G G' E.
  destruct (csem_el_lvl _ _ _ _ _ H _ _ _ _ _ Hs G G' E) as (R & D).
  exists R; exact (teq_lift_l _ _ _ _ _ _ _ _ D G G').
Qed.

(** The rule [TE_El_lift]. *)
Corollary csem_el_lift phi Gamma a l : csem_has_ty phi Gamma a (TU l) ->
  csem_ty_eq phi Gamma (TEl (clift a)) (TEl a).
Proof. apply csem_el_lift_eq. Qed.

(** * Examples *)

(** The lift of a variable of type [TU 0] decodes to the variable's
    decoding. *)
Example csem_el_lift_var : csem_ty_eq [] [TU 0] (TEl (clift (var 0))) (TEl (var 0)).
Proof.
  assert (HG : csem_ctx [] [TU 0]) by (apply csem_ctx_cons; [exact I | apply csem_univ; exact I]).
  apply (csem_el_lift _ _ _ 0), csem_var; [exact HG |].
  exact (in_here [] (TU 0)).
Qed.
