(** Derivations at the relation of their left closure, for C4's
    completeness model (C4's Norm, part (n3d8d1),
    docs/plans/c4-norm.md): a derivation moves along an equal relation,
    so closures equal at a level are equal there with the relation at
    the left closure ([cper]) as their relation, at that level and any
    larger; and a neutral reflected at equal closures is related to
    itself, at every level. The rules of formation (NbeSemForm.v)
    choose these relations at the parts of [Π] and [Σ] types.

    Source: Written here, for C4's relations indexed by the relation of
    their elements (NbePer.v), as McTT's [per_univ_elem]; C3's [cteq]
    has no relation index, so C3 has no counterpart. The reflection
    law is NbeRbPi.v's [creflect_rel] at the levels' relations.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeCtx, CartesianUniverses.NbeStatTeq,
    CartesianUniverses.NbeRbPi, CartesianUniverses.NbePerLevels,
    CartesianUniverses.NbeShiftLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbeStatTeq NbeRbPi NbePerLevels NbeShiftLaws.
From Loquat.CartesianUniverses Require Export NbeCtx.

(** * Derivations at the relation of their left closure *)

(** A derivation moves along an equal relation. *)
Lemma teq_releq l U A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> forall R', releq R' R ->
  teq_ l U A rho delta A' rho' delta' R'.
Proof.
  induction 1; intros R2 E.
  all: try (econstructor; solve [eassumption | eapply releq_trans; eassumption | eauto]).
Qed.

(** Equal closures are equal with the relation at the left closure as
    their relation. *)
Lemma cteq_cper l A rho delta A' rho' delta' : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> teq l A rho delta A' rho' delta' (cper A rho delta).
Proof.
  intros Gr Gr' (R & D); apply (teq_releq _ _ _ _ _ _ _ _ _ D).
  intros c c'; exact (cper_iff _ _ _ _ _ _ _ _ c c' Gr Gr' D).
Qed.

(** The same, at any larger level. *)
Lemma cteq_cper_le l l' A rho delta A' rho' delta' : l <= l' -> cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> teq l' A rho delta A' rho' delta' (cper A rho delta).
Proof. intros Hl Gr Gr' T; exact (teq_cumu _ _ _ _ _ _ _ _ _ Hl (cteq_cper _ _ _ _ _ _ _ Gr Gr' T)). Qed.

(** A neutral reflected at equal closures is related to itself, at
    every level. *)
Lemma creflect_rel_lvl l A rho delta A' rho' delta' R e : cereg rho -> cereg rho' -> nterm e ->
  teq l A rho delta A' rho' delta' R -> R (creflect A rho delta e) (creflect A' rho' delta' e).
Proof.
  intros Gr Gr' He D.
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D Gr Gr') as (Hr & _).
  exact (creflect_rel l (uels l) (fun j _ => uels_creg l j) (fun j Hj => proj1 (uels_laws l j Hj))
    (fun j Hj => proj2 (uels_laws l j Hj)) (fun j _ => uels_shift l j)
    _ _ _ _ _ _ _ _ Gr Gr' He D Hr).
Qed.

(** * Examples *)

(** [bool]'s closures are equal at the level [0] with the relation at
    the left closure. *)
Example teq_bool_cper rho delta rho' delta' : cereg rho -> cereg rho' ->
  teq 0 TBool rho delta TBool rho' delta' (cper TBool rho delta).
Proof.
  intros Gr Gr'; apply cteq_cper; [exact Gr | exact Gr' |].
  exists bool_rel; apply teq_bool, releq_refl.
Qed.
