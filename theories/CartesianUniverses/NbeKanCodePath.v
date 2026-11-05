(** The Kan clause at the codes of path types in C4's completeness model
    (C4's Norm, part (n3d8h3d1), docs/plans/c4-norm.md): the predicate at
    the abstraction of the code's decoding, a path type whose line is the
    decoding of a slot, is NbeKanPathAny.v's [ckan_at_path_any]. The slot
    at a point of the line and of the path computes as the line's code
    there (NbeKanCodePi.v's [slots_reach_at], NbeSlotCof.v's
    [slot_cof_plam]), which its judgment relates at [TU l]; the endpoints
    ask nothing.

    Source: Written here, after NbeKanCodePi.v's [csem_kan_cpi]; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanCodePi,
    CartesianUniverses.NbeKanPathAny, CartesianUniverses.NbeSlotCof,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeKanU, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanCodePi.
From Loquat.CartesianUniverses Require Import NbeKanPathAny NbeSlotCof NbeSemDsubst NbeKanU.
Import ListNotations.

Theorem csem_kan_cpath phi Gamma l a a0 a1 : csem_ctx phi Gamma ->
  csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) a a (TU l) -> csem_kan phi Gamma l (cpath a a0 a1).
Proof.
  intros HG (_ & Ha).
  apply (csem_kan_code _ _ _ HG _ (fun tau => TPath (TEl (tm_subst (dlift tau) a)) (tm_subst tau a0) (tm_subst tau a1)));
    [intros tau n R D; reflexivity |].
  intros tau R D u v A' rho1 Hs G E Ru Rv G2.
  set (X := TPath (TEl (tm_subst (dlift tau) a)) (tm_subst tau a0) (tm_subst tau a1)).
  apply (ckan_at_path_any l l (tslot [false] 2) _ _ _ _ dvar (cereg_abs_env _ _ _ _ Ru Rv G) G2).
  intros E1 D1 x r K.
  destruct (slots_reach_at R D (ty_dsubst D X) u v G Ru Rv _ _ x K) as (R1 & D2 & K2 & Q & S).
  destruct (kreach_reg _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv G) (cereg_abs_env _ _ _ _ Ru Rv G) K) as (G1 & _).
  destruct (kreach_reg _ _ _ _ _ _ G G K2) as (GR1 & _).
  destruct (reach_csub _ _ HG _ _ _ _ _ _ Hs G E K2) as (S1 & _ & _ & E1a).
  pose proof (Ha _ _ _ _ _ (Instances.sat_shift _ r _ S1) GR1 GR1 (csub_per_dlift _ _ _ _ _ _ r GR1 GR1 E1a)) as H.
  cbn [ty_subst] in H.
  pose proof (slot_cof_plam [] E1 R1 (dscons x D1) 2 _ r G1 GR1 (S 0 _ eq_refl)) as C.
  exact (slot_part_univ l R D (ty_dsubst D X) u v G (dup D) _ _ _ _ _ _ GR1 (creg_eval _ _ _ G1) C
    (seq_sym _ _ (seq_point_dup_comp _ _ _ _ Q)) (cper_univ_move _ _ _ R D _ _ H)).
Qed.

(** * Examples *)

(** The clause at the code of a path type in [bool], whatever its
    endpoints. *)
Example csem_kan_cpath_bool phi Gamma l a0 a1 : csem_ctx phi Gamma ->
  csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (cbool l) (cbool l) (TU l) ->
  csem_kan phi Gamma l (cpath (cbool l) a0 a1).
Proof. apply csem_kan_cpath. Qed.
