(** The typing of the right side of C3's Kan equation of path types:
    the [com] under [Λx] in [com_path] has the premises of a [com] when
    the left side does, and [com_path] has the type of the left side.

    Source: Written here, following C2's ComPathTyping.v (CartesianGlue),
    and through it C1c's ComPathTyping.v
    (CartesianPiSigma), whose statements hold unchanged over C3's
    judgments, for the equation of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.10 (p. 447). At the start of the composition
    the tube is the base: on [α] by the left side's agreement with its
    base, on [x = 0] and [x = 1] because the base is a path with the
    line's endpoints. At [x = 0] and [x = 1] the composition is its
    tube, so [com_path] has the endpoints of the left side's type.
    The proofs are LibCubical.ComPathTyping's, taken at this row's
    judgments.

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.KanTyping, CartesianInterval.Unify,
    CartesianInterval.Stages, LibCubical.ComPathTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export KanTyping.
From Loquat.CartesianInterval Require Import Unify Stages.
From Loquat.LibCubical Require ComPathTyping.
Import ListNotations.

(** * The [com] under [Λx] and the type of [com_path]

    The theorems below are proved by LibCubical.ComPathTyping's, taken
    at C1a's and this row's syntax, judgments, definitions and rules:
    [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 dsubst dscons dshift dup
  dshift_dim dins1 dswap csubst cshift cshift_ctx csubst1 ceq cor entails
  cof_le entails_unifier
  ty tm ty_dsubst tm_dsubst ty_dshift tm_dshift ty_dsubst1 tm_dsubst1
  dshift_ctx TPath papp plam tsplit com com_path wf_ty has_ty ty_eq tm_eq
  kan_ok com_path_cof com_path_tube com_path_base
  (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ H => H)
  dsubst_shift_dim csubst1_shift map_csubst_id E_hyp Entailment.E_refl
  E_or_l E_or_r unifier_pin0 dswap_dscons_shift dins1_dscons_shift
  dvar0_dup_dshift dup_dshift_dscons dshift_dscons dup_dscons_swap
  dup_dscons2 dins1_dscons2
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ _ _ _ => eq_refl) (fun _ => eq_refl)
  ty_dsubst_ext tm_dsubst_ext ty_dsubst_comp tm_dsubst_comp dctx_id
  ty_dsubst_dsubst1 ty_dsubst_id
  T_papp (fun phi Gamma A t a0 a1 _ => T_plam phi Gamma A t a0 a1)
  TE_sym E_trans E_com_tube wf_ty_dsubst1 has_ty_dsubst1
  has_ty_dshift (proj2 (proj2 (proj2 (proj2 judg_dsubst)))) ty_eq_dsubst_conv
  wf_ty_incl tm_eq_cof_le wf_path_inv split3_eq has_ty_kan ctx_dsubst_shift2
  com_path_parts com_path_tube_typed).

Theorem kan_ok_path_body phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A)
    (dshift_dim r) (dshift_dim r') (com_path_cof a)
    (com_path_tube a0 a1 a t) (com_path_base b).
Proof. apply (gen LibCubical.ComPathTyping.kan_ok_path_body). Qed.

Theorem has_ty_com_path phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  has_ty phi Gamma (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof. apply (gen LibCubical.ComPathTyping.has_ty_com_path). Qed.
