(** Examples of each judgment of C1b: a context, a path type, the
    constant path and its endpoints, coercion in [bool], a dependent
    [if], a system over the boundary of a line, and the equality of
    types under [0 = 1].

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §§2.4–2.13, whose rules [Typing.v] states.

    System: CartesianPaths. Layer: specification.
    Dependencies: CartesianPaths.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Typing.
Import ListNotations.

(** The constant path at [true], [Λx.true]. *)
Definition refl_true : tm := plam ttrue.

Example ctx_bool : wf_ctx [] [TBool].
Proof. apply C_cons; [apply C_nil | apply W_bool, C_nil]. Qed.

Lemma ty_bool_closed phi : wf_ty phi [] TBool.
Proof. apply W_bool, C_nil. Qed.

Lemma true_closed phi : has_ty phi [] ttrue TBool.
Proof. apply T_true, C_nil. Qed.

Example ty_path_true : wf_ty [] [] (TPath TBool ttrue ttrue).
Proof. apply W_path; [apply ty_bool_closed | apply true_closed | apply true_closed]. Qed.

Example refl_true_typed : has_ty [] [] refl_true (TPath TBool ttrue ttrue).
Proof.
  apply T_plam; [apply true_closed | |]; apply E_refl, true_closed.
Qed.

(** The constant path starts at [true]: [(Λx.true) 0 ≡ true]. *)
Example refl_true_0 : tm_eq [] [] (papp refl_true d0) ttrue TBool.
Proof. exact (E_papp0 _ _ TBool ttrue ttrue _ refl_true_typed). Qed.

(** [Λx.true] applied to a variable is [true], by β. *)
Example refl_true_beta : tm_eq [] [] (papp refl_true (dvar 3)) ttrue TBool.
Proof. exact (E_path_beta _ _ TBool ttrue ttrue ttrue (dvar 3) refl_true_typed). Qed.

(** Coercion along the constant line [bool] from 0 to 1 is typed. *)
Example coe_true_typed : has_ty [] [] (coe TBool d0 d1 ttrue) TBool.
Proof.
  apply (T_com [] [] TBool d0 d1 cbot abort ttrue).
  - apply ty_bool_closed.
  - apply T_abort; [apply E_hyp; now left | apply ty_bool_closed].
  - apply true_closed.
  - apply E_sym, E_absurd; [apply E_hyp; now left | apply true_closed].
Qed.

(** Coercion of [true] in [bool] computes to [true], the tube being
    [true] under the false cofibration. *)
Example coe_true : tm_eq [] [] (coe TBool d0 d1 ttrue) ttrue TBool.
Proof.
  apply E_com_true.
  - exact coe_true_typed.
  - apply E_sym, E_absurd; [apply E_hyp; now left | apply true_closed].
  - apply E_refl, true_closed.
Qed.

(** Negation by a constant motive: [if_{_.bool}(true, false, true)]. *)
Example if_true_typed : has_ty [] [] (tif TBool ttrue tfalse ttrue) TBool.
Proof.
  apply (T_if [] [] TBool ttrue tfalse ttrue).
  - apply W_bool, ctx_bool.
  - apply true_closed.
  - apply T_false, C_nil.
  - apply true_closed.
Qed.

Example if_true : tm_eq [] [] (tif TBool ttrue tfalse ttrue) tfalse TBool.
Proof. exact (E_if_true [] [] TBool tfalse ttrue if_true_typed). Qed.

(** On the boundary [x = 0 ∨ x = 1] of a line, a system that is
    [true] on each end. *)
Definition boundary : cof := cor (ceq (dvar 0) d0) (ceq (dvar 0) d1).

Example split_typed :
  has_ty [boundary] [] (tsplit (ceq (dvar 0) d0) ttrue (ceq (dvar 0) d1) ttrue)
    TBool.
Proof.
  apply T_split.
  - apply E_hyp; now left.
  - apply ty_bool_closed.
  - apply true_closed.
  - apply true_closed.
  - apply E_refl, true_closed.
Qed.

Example split_left :
  tm_eq [ceq (dvar 0) d0; boundary] []
    (tsplit (ceq (dvar 0) d0) ttrue (ceq (dvar 0) d1) tfalse) ttrue TBool.
Proof.
  apply E_split_l; [|apply E_hyp; now left].
  apply T_split.
  - apply E_hyp; right; now left.
  - apply ty_bool_closed.
  - apply true_closed.
  - apply T_false, C_nil.
  - (* Both ends hold, so [0 = 1]. *)
    apply E_trans with abort.
    + apply E_absurd; [|apply true_closed].
      apply (dim_conv_trans _ _ (dvar 0)).
      * apply dim_conv_sym, E_hyp; right; now left.
      * apply E_hyp; now left.
    + apply E_sym, E_absurd; [|apply T_false, C_nil].
      apply (dim_conv_trans _ _ (dvar 0)).
      * apply dim_conv_sym, E_hyp; right; now left.
      * apply E_hyp; now left.
Qed.

(** Under [0 = 1] any two types are equal. *)
Example ty_eq_absurd :
  ty_eq [cbot] [] TBool (TPath TBool ttrue tfalse).
Proof.
  apply TE_absurd; [apply E_hyp; now left | apply ty_bool_closed|].
  apply W_path; [apply ty_bool_closed | apply true_closed | apply T_false, C_nil].
Qed.
