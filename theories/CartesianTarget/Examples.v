(** Examples of C5's judgments at its new types: natural numbers and
    their recursor and composition, the empty type, unit and its η,
    sums and their recursor, identity types, reflexivity and J, and
    the codes of the new types.

    Source: Written here, following C4's [Examples.v]
    (CartesianUniverses); Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.14 (pp. 451–452) and §2.16 (pp. 453–455).

    System: CartesianTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Typing.
Import ListNotations.

(** * Natural numbers *)

Example one_typed phi : has_ty phi [] (tsucc tzero) TNat.
Proof. apply T_succ, T_zero, C_nil. Qed.

(** Doubling: the step adds two to the result of the recursion, the
    variable 0 of the step's context. *)
Definition double (n : tm) : tm := natrec TNat tzero (tsucc (tsucc (var 0))) n.

Example double_typed phi n :
  has_ty phi [] n TNat -> has_ty phi [] (double n) TNat.
Proof.
  intros Hn; unfold double; change TNat with (ty_subst1 n TNat) at 2; apply T_natrec.
  - apply W_nat, C_cons; [apply C_nil | apply W_nat, C_nil].
  - apply T_zero, C_nil.
  - assert (Hc : wf_ctx phi [TNat; TNat])
      by (repeat apply C_cons; try apply C_nil; apply W_nat;
          repeat apply C_cons; try apply C_nil; apply W_nat, C_nil).
    apply T_succ, T_succ, T_var; [exact Hc | apply (in_here _ TNat)].
  - exact Hn.
Qed.

Example double_zero phi : tm_eq phi [] (double tzero) tzero TNat.
Proof. apply (E_natrec_zero _ _ TNat), double_typed, T_zero, C_nil. Qed.

(** The recursor on [succ n] is its step at [n] and the recursion on
    [n]. *)
Example double_succ phi n :
  has_ty phi [] n TNat ->
  tm_eq phi [] (double (tsucc n)) (tsucc (tsucc (double n))) TNat.
Proof.
  intros Hn.
  apply (E_natrec_succ _ _ TNat), double_typed, T_succ, Hn.
Qed.

(** Coercion in [nat], the composition with the empty tube, is the
    identity on [zero]. *)
Example coe_zero :
  tm_eq [] [] (coe TNat d0 d1 tzero) tzero TNat.
Proof.
  assert (Hbot : entails [cbot] cbot) by apply entails_head.
  apply E_com_zero.
  - change TNat with (ty_dsubst1 d1 TNat) at 2; apply T_com.
    + apply W_nat, C_nil.
    + apply T_abort; [exact Hbot | apply W_nat, C_nil].
    + apply T_zero, C_nil.
    + apply E_sym, E_absurd; [exact Hbot | apply T_zero, C_nil].
  - apply E_sym, E_absurd; [exact Hbot | apply T_zero, C_nil].
  - apply Typing.E_refl, T_zero, C_nil.
Qed.

(** * The empty type, unit and sums *)

Example emptyrec_typed phi :
  has_ty phi [TEmpty] (emptyrec TBool (var 0)) TBool.
Proof.
  assert (Hc : wf_ctx phi [TEmpty]) by (apply C_cons; [apply C_nil | apply W_empty, C_nil]).
  change TBool with (ty_subst1 (var 0) TBool) at 2; apply T_emptyrec.
  - apply W_bool, C_cons; [exact Hc | apply W_empty, Hc].
  - apply T_var; [exact Hc | apply (in_here _ TEmpty)].
Qed.

(** Every element of [unit] is [tstar], a variable too. *)
Example unit_eta phi : tm_eq phi [TUnit] (var 0) tstar TUnit.
Proof.
  apply E_unit_eta, T_var; [| apply (in_here _ TUnit)].
  apply C_cons; [apply C_nil | apply W_unit, C_nil].
Qed.

Example inl_typed phi : has_ty phi [] (tinl ttrue) (TSum TBool TUnit).
Proof.
  apply T_inl; [apply W_bool, C_nil | apply W_unit, C_nil | apply T_true, C_nil].
Qed.

(** The recursor on [inl t] is its left branch at [t]. *)
Example sumrec_inl phi :
  tm_eq phi [] (sumrec TBool (var 0) tfalse (tinl ttrue)) ttrue TBool.
Proof.
  assert (Hs : wf_ty phi [] (TSum TBool TUnit))
    by (apply W_sum; [apply W_bool, C_nil | apply W_unit, C_nil]).
  apply (E_sumrec_inl _ _ TBool TUnit TBool (var 0) tfalse ttrue).
  - apply W_bool, C_cons; [apply C_nil | exact Hs].
  - apply W_bool, C_nil.
  - apply W_unit, C_nil.
  - apply T_var; [| apply (in_here _ TBool)].
    apply C_cons; [apply C_nil | apply W_bool, C_nil].
  - apply T_false, C_cons; [apply C_nil | apply W_unit, C_nil].
  - apply T_true, C_nil.
Qed.

(** * Identity types *)

(** [refl_0], [(0 = 0, Λ_.0)], whose path is constant under any
    cofibration. *)
Example refl_typed phi : has_ty phi [] (trefl tzero) (TId TNat tzero tzero).
Proof.
  assert (Hp : forall psi, has_ty psi [] (plam tzero) (TPath TNat tzero tzero)).
  { intros psi; apply T_plam; [apply W_nat, C_nil | apply T_zero, C_nil | |];
      apply Typing.E_refl, T_zero, C_nil. }
  apply T_idpair.
  - apply W_id; [apply W_nat, C_nil | apply T_zero, C_nil | apply T_zero, C_nil].
  - apply Hp.
  - apply Typing.E_refl, Hp.
Qed.

(** Two elements of an identity type with interprovable cofibrations,
    here [0 = 0] and [0 = 0 ∧ 0 = 0], and equal paths are equal. *)
Example idpair_cof_eq phi :
  tm_eq phi [] (trefl tzero) (idpair (cand ctop ctop) (plam tzero))
    (TId TNat tzero tzero).
Proof.
  apply E_idpair.
  - apply refl_typed.
  - split.
    + apply E_and_intro; apply entails_head.
    + apply (E_and_elim _ ctop ctop); [apply entails_head | apply E_hyp; now left].
  - apply Typing.E_refl, T_plam; [apply W_nat, C_nil | apply T_zero, C_nil | |];
      apply Typing.E_refl, T_zero, C_nil.
  - apply Typing.E_refl, T_plam; [apply W_nat, C_nil | apply T_zero, C_nil | |];
      apply Typing.E_refl, T_zero, C_nil.
Qed.

(** J at a constant motive, on [refl_0]. *)
Example idJ_typed phi :
  has_ty phi [] (idJ TNat TNat tzero (trefl tzero)) TNat.
Proof.
  assert (Hs : wf_ty phi [] (singleton TNat tzero)).
  { apply W_sigma; [apply W_nat, C_nil |].
    assert (Hc : wf_ctx phi [TNat]) by (apply C_cons; [apply C_nil | apply W_nat, C_nil]).
    apply W_id; [apply W_nat, Hc | | apply T_zero, Hc].
    apply T_var; [exact Hc | apply (in_here _ TNat)]. }
  change TNat with (ty_subst1 (pair tzero (trefl tzero)) TNat) at 3.
  apply (T_idJ _ _ _ _ tzero).
  - apply refl_typed.
  - apply W_nat, C_nil.
  - exact Hs.
  - apply W_nat, C_cons; [apply C_nil | exact Hs].
  - apply T_zero, C_nil.
  - apply W_id; [apply W_nat, C_nil | apply T_zero, C_nil | apply T_zero, C_nil].
Qed.

(** J on a pair is transport along the contractibility of singletons
    (§2.16, p. 454). *)
Example idJ_refl phi :
  tm_eq phi [] (idJ TNat TNat tzero (trefl tzero))
    (idJ_pair TNat TNat tzero ctop (plam tzero)) TNat.
Proof.
  assert (Hs : wf_ty phi [] (singleton TNat tzero)).
  { apply W_sigma; [apply W_nat, C_nil |].
    assert (Hc : wf_ctx phi [TNat]) by (apply C_cons; [apply C_nil | apply W_nat, C_nil]).
    apply W_id; [apply W_nat, Hc | | apply T_zero, Hc].
    apply T_var; [exact Hc | apply (in_here _ TNat)]. }
  assert (Hp : forall psi, has_ty psi [] (plam tzero) (TPath TNat tzero tzero)).
  { intros psi; apply T_plam; [apply W_nat, C_nil | apply T_zero, C_nil | |];
      apply Typing.E_refl, T_zero, C_nil. }
  apply (E_idJ_pair phi [] TNat tzero tzero TNat tzero ctop (plam tzero)).
  - apply W_id; [apply W_nat, C_nil | apply T_zero, C_nil | apply T_zero, C_nil].
  - apply Hp.
  - apply Typing.E_refl, Hp.
  - apply W_nat, C_nil.
  - exact Hs.
  - apply W_nat, C_cons; [apply C_nil | exact Hs].
  - apply T_zero, C_nil.
Qed.

(** * Codes *)

Example cnat_typed phi : has_ty phi [] (cnat 0) (TU 0).
Proof. apply T_cnat, C_nil. Qed.

Example El_cnat phi : ty_eq phi [] (TEl (cnat 0)) TNat.
Proof. apply TE_El_nat, C_nil. Qed.

Example csum_typed phi : has_ty phi [] (csum (cnat 0) (cunit 0)) (TU 0).
Proof. apply T_csum; [apply cnat_typed | apply T_cunit, C_nil]. Qed.

Example El_csum phi :
  ty_eq phi [] (TEl (csum (cnat 0) (cunit 0))) (TSum (TEl (cnat 0)) (TEl (cunit 0))).
Proof. apply (TE_El_sum _ _ 0), csum_typed. Qed.

(** The code of [Id_nat(0, 0)], with [0] typed at the decoding of the
    code of [nat]. *)
Example cid_typed phi : has_ty phi [] (cid (cnat 0) tzero tzero) (TU 0).
Proof.
  assert (H0 : has_ty phi [] tzero (TEl (cnat 0)))
    by (apply (T_conv _ _ _ TNat); [apply T_zero, C_nil | apply TE_sym, El_cnat]).
  apply T_cid; [apply cnat_typed | exact H0 | exact H0].
Qed.

Example El_cid phi :
  ty_eq phi [] (TEl (cid (cnat 0) tzero tzero)) (TId (TEl (cnat 0)) tzero tzero).
Proof. apply (TE_El_id _ _ 0), cid_typed. Qed.

Example clift_cempty phi : tm_eq phi [] (clift (cempty 0)) (cempty 1) (TU 1).
Proof. apply E_lift_empty, C_nil. Qed.
