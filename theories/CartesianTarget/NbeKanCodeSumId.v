(** The Kan clause at the codes of sums and identity types in C5's
    completeness model: the predicate at the abstraction of the code's
    decoding, a sum of decodings of two slots or an identity type in
    the decoding of one, is NbeKanElAny.v's [ckan_at_sum_any] or
    [ckan_at_id_any]. The slot of the [k]th part at a point of the
    line computes as that part there (NbeKanCodePi.v's
    [slots_reach_at] and [slot_part_univ]; [slot_reach_k]), which its
    judgment relates at [TU l] at every pair reached
    ([code_reach]); an identity type's endpoints ask nothing. So
    [csem_kan_csum] and [csem_kan_cid], as NbeKanCodePi.v's
    [csem_kan_csigma] and NbeKanCodePath.v's [csem_kan_cpath]. A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanCodePi.v and
    NbeKanCodePath.v (CartesianUniverses), whose headers give the
    sources; C4 has no sums or identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanCodePi.
From Loquat.CartesianTarget Require Import NbeKanElAny NbeKanU NbeComEl.
Import ListNotations.

(** * The slots at the pairs reached *)

(** The slot of a part that is the instance of [a], read at a pair
    reached from the abstraction's environment, is related at [TU l]
    where [a] is at every pair reached from [R]. *)
Lemma slot_reach_k l a R D A0 u v k : cereg R -> creg u -> creg v ->
  nth_error (ty_parts [] A0) k = Some (tm_dsubst D a) ->
  (forall R1 D1, kreach R R D R1 R1 D1 -> exists c, cper (TU l) R D (ceval a R1 D1) c) ->
  forall E1 D1 x, kreach (abs_env u v (ty_parts [] A0) R) (abs_env u v (ty_parts [] A0) R) dvar E1 E1 D1 ->
  exists c, cper (TU l) (abs_env u v (ty_parts [] A0) R) dvar (ceval (tslot [] (2 + k)) E1 (dscons x D1)) c.
Proof.
  intros G Ru Rv Hp HA E1 D1 x K; destruct (slots_reach_at R D A0 u v G Ru Rv _ _ x K) as (R1 & D2 & K2 & Q & S).
  destruct (kreach_reg _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv G) (cereg_abs_env _ _ _ _ Ru Rv G) K) as (G1 & _).
  destruct (kreach_reg _ _ _ _ _ _ G G K2) as (GR1 & _).
  destruct (HA _ _ K2) as (c0 & H0).
  exact (slot_part_univ l R D A0 u v G D _ a _ _ _ _ GR1 (creg_eval _ _ _ G1) (S k _ Hp) Q H0).
Qed.

(** A code judged in [TU l] is related there at every pair reached. *)
Lemma code_reach phi Gamma l a tau R D : csem_tm_eq phi Gamma a a (TU l) -> csat D phi -> cereg R ->
  csub_per Gamma D tau R tau R ->
  forall R1 D1, kreach R R D R1 R1 D1 -> exists c, cper (TU l) R D (ceval (tm_subst tau a) R1 D1) c.
Proof.
  intros Ha Hs G E R1 D1 K; destruct (reach_csub _ _ (proj1 (proj1 Ha)) _ _ _ _ _ _ Hs G E K) as (S1 & G1 & _ & E1).
  pose proof (proj2 Ha _ _ _ _ _ S1 G1 G1 E1) as H; cbn [ty_subst] in H.
  eexists; exact (cper_univ_move _ _ _ R D _ _ H).
Qed.

(** * The clauses *)

Theorem csem_kan_csum phi Gamma l a b : csem_tm_eq phi Gamma a a (TU l) -> csem_tm_eq phi Gamma b b (TU l) ->
  csem_kan phi Gamma l (csum a b).
Proof.
  intros Ha Hb.
  apply (csem_kan_code _ _ _ (proj1 (proj1 Ha)) _ (fun tau => TSum (TEl (tm_subst tau a)) (TEl (tm_subst tau b))));
    [intros tau n R D; reflexivity |].
  intros tau R D u v A' rho1 Hs G E Ru Rv G2.
  set (X := TSum (TEl (tm_subst tau a)) (TEl (tm_subst tau b))).
  apply (ckan_at_sum_any l l (tslot [] 2) (tslot [] 3) _ _ dvar (cereg_abs_env _ _ _ _ Ru Rv G) G2).
  - exact (slot_reach_k l _ R D (ty_dsubst D X) u v 0 G Ru Rv eq_refl (code_reach _ _ _ _ _ _ _ Ha Hs G E)).
  - exact (slot_reach_k l _ R D (ty_dsubst D X) u v 1 G Ru Rv eq_refl (code_reach _ _ _ _ _ _ _ Hb Hs G E)).
Qed.

Theorem csem_kan_cid phi Gamma l a a0 a1 : csem_tm_eq phi Gamma a a (TU l) -> csem_kan phi Gamma l (cid a a0 a1).
Proof.
  intros Ha.
  apply (csem_kan_code _ _ _ (proj1 (proj1 Ha)) _ (fun tau => TId (TEl (tm_subst tau a)) (tm_subst tau a0) (tm_subst tau a1)));
    [intros tau n R D; reflexivity |].
  intros tau R D u v A' rho1 Hs G E Ru Rv G2.
  set (X := TId (TEl (tm_subst tau a)) (tm_subst tau a0) (tm_subst tau a1)).
  apply (ckan_at_id_any l l (tslot [] 2) _ _ _ _ dvar (cereg_abs_env _ _ _ _ Ru Rv G) G2).
  exact (slot_reach_k l _ R D (ty_dsubst D X) u v 0 G Ru Rv eq_refl (code_reach _ _ _ _ _ _ _ Ha Hs G E)).
Qed.

(** * Examples *)

(** The clause at the code of [bool + bool], from the parts' judgments. *)
Example csem_kan_csum_bool phi Gamma l : csem_tm_eq phi Gamma (cbool l) (cbool l) (TU l) ->
  csem_kan phi Gamma l (csum (cbool l) (cbool l)).
Proof. intros H; exact (csem_kan_csum _ _ _ _ _ H H). Qed.

(** The clause at the code of an identity type in [bool], whatever its
    endpoints. *)
Example csem_kan_cid_bool phi Gamma l a0 a1 : csem_tm_eq phi Gamma (cbool l) (cbool l) (TU l) ->
  csem_kan phi Gamma l (cid (cbool l) a0 a1).
Proof. apply csem_kan_cid. Qed.
