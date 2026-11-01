(** The decoding of a lift in C4's completeness model (C4's Norm, part
    (n3d8e6b1), docs/plans/c4-norm.md): the lift of a code of a
    universe decodes to what the code decodes to (Typing.v's
    [TE_El_lift]; NbeSemJudg.v states the judgments).

    Source: Written here. C3 (CartesianCircle) has no universes. Codes
    equal at a universe decode to equal types (NbeSemEl.v's
    [csem_el_lvl]), and the decoding of the lift of a code is the lift
    of the code's decoding, equal to it with the same relation
    (NbePerLift.v's [teq_lift]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemEl, CartesianUniverses.NbePerLift,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeSemEl NbePerLift.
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
