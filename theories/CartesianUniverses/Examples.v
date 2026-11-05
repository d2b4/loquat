(** Examples of the judgments of C4 that C3 does not have: the universes
    are types, the codes of [bool], of a function type and of a smaller
    universe are elements of them that decode to the types they code, an
    element of a type is one of the decoding of its code, a lift
    decodes as its code does and commutes with the code of [bool], and
    the composition in a universe is [com_u], which under its tube's
    cofibration equals the tube's code, as [E_cglue_face] equates a
    Glue code with its part where its cofibration holds.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.12 (pp. 449–450), and D3's rules of the
    universes (MLTTUniverses' [DeclarativeTyping.v]), whose rules
    [Typing.v] states; C3's [Examples.v] (CartesianCircle) has examples
    of the rules C4 shares with C3.

    System: CartesianUniverses. Layer: specification.
    Dependencies: CartesianUniverses.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export Typing.
Import ListNotations.

(** * Universes and codes *)

Example U_typed phi l : wf_ty phi [] (TU l).
Proof. apply W_U, C_nil. Qed.

Example cbool_typed phi : has_ty phi [] (cbool 0) (TU 0).
Proof. apply T_cbool, C_nil. Qed.

(** [El] of the code of [bool] is [bool], so [true] is an element of
    it. *)
Example El_cbool phi : ty_eq phi [] (TEl (cbool 0)) TBool.
Proof. apply TE_El_bool, C_nil. Qed.

Example true_El_cbool phi : has_ty phi [] ttrue (TEl (cbool 0)).
Proof. apply (T_conv _ _ _ TBool); [apply T_true, C_nil | apply TE_sym, El_cbool]. Qed.

(** The code of [bool → bool], whose codomain is typed in the context
    extended by the decoding of its domain. *)
Example cpi_typed phi : has_ty phi [] (cpi (cbool 0) (cbool 0)) (TU 0).
Proof.
  apply T_cpi; [apply cbool_typed |].
  apply T_cbool, C_cons; [apply C_nil | apply (W_El _ _ 0), cbool_typed].
Qed.

Example El_cpi phi :
  ty_eq phi [] (TEl (cpi (cbool 0) (cbool 0))) (TPi (TEl (cbool 0)) (TEl (cbool 0))).
Proof. apply (TE_El_pi _ _ 0), cpi_typed. Qed.

(** The code of [U 0] in [U 1]. *)
Example cU_typed phi : has_ty phi [] (cU 1 0) (TU 1).
Proof. apply T_cU; [apply C_nil | auto]. Qed.

Example El_cU phi : ty_eq phi [] (TEl (cU 1 0)) (TU 0).
Proof. apply TE_El_U; [apply C_nil | auto]. Qed.

(** * Lifts *)

Example clift_typed phi : has_ty phi [] (clift (cbool 0)) (TU 1).
Proof. apply T_clift, cbool_typed. Qed.

Example El_clift phi : ty_eq phi [] (TEl (clift (cbool 0))) (TEl (cbool 0)).
Proof. apply (TE_El_lift _ _ 0), cbool_typed. Qed.

Example clift_cbool phi : tm_eq phi [] (clift (cbool 0)) (cbool 1) (TU 1).
Proof. apply E_lift_bool, C_nil. Qed.

(** * The composition in a universe *)

(** A composition in [U l] is the Glue type along the system of codes
    of [ComU.v]. *)
Example com_U phi l r r' a t b :
  has_ty phi [] (com (TU l) r r' a t b) (TU l) ->
  tm_eq phi [] (com (TU l) r r' a t b) (com_u r r' a t b) (TU l).
Proof. intros H; exact (E_com_U _ _ _ _ _ _ _ _ H). Qed.

(** Under the tube's cofibration, here [0 = 0], the composition is also
    its tube at the target, so the Glue code [com_u] equals the code
    [bool] of its part. *)
Example com_u_tube :
  tm_eq [] [] (com_u d0 d1 (ceq d0 d0) (cbool 0) (cbool 0)) (cbool 0) (TU 0).
Proof.
  assert (H : has_ty [] [] (com (TU 0) d0 d1 (ceq d0 d0) (cbool 0) (cbool 0)) (TU 0)).
  { change (TU 0) with (ty_dsubst1 d1 (TU 0)) at 2; apply T_com.
    - apply W_U, C_nil.
    - apply T_cbool, C_nil.
    - apply T_cbool, C_nil.
    - apply Typing.E_refl, T_cbool, C_nil. }
  apply (E_trans _ _ _ (com (TU 0) d0 d1 (ceq d0 d0) (cbool 0) (cbool 0))).
  - exact (E_sym _ _ _ _ _ (E_com_U _ _ _ _ _ _ _ _ H)).
  - exact (E_com_tube _ _ _ _ _ _ _ _ H (Entailment.E_refl _ _)).
Qed.
