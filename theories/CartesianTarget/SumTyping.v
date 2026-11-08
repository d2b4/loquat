(** The typing of the right sides of [sumrec]'s equations in C5: on
    [inl t], its left branch at [t], and on [inr t], its right branch
    at [t].

    Source: Written here. The equations are C5's [E_sumrec_inl] and
    [E_sumrec_inr] ([Typing.v]); the form follows [NatrecTyping.v].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Functionality.
From Loquat.CartesianTarget Require Import EquivTyping.
Import ListNotations.

(** The branch's type at [t] is the motive at the injection of [t]. *)
Lemma ty_subst1_sumrec_inl t C :
  ty_subst1 t (sumrec_inl_ty C) = ty_subst1 (tinl t) C.
Proof.
  unfold ty_subst1, sumrec_inl_ty; rewrite ty_subst_comp.
  apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_subst1_sumrec_inr t C :
  ty_subst1 t (sumrec_inr_ty C) = ty_subst1 (tinr t) C.
Proof.
  unfold ty_subst1, sumrec_inr_ty; rewrite ty_subst_comp.
  apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

Theorem has_ty_sumrec_inl phi Gamma A C l t :
  has_ty phi (A :: Gamma) l (sumrec_inl_ty C) -> has_ty phi Gamma t A ->
  has_ty phi Gamma (tm_subst1 t l) (ty_subst1 (tinl t) C).
Proof.
  intros Hl Ht; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Ht) as HG.
  rewrite <- ty_subst1_sumrec_inl.
  exact (has_ty_subst _ _ _ _ _ _ Hl (subst_ok_one _ _ _ _ HG Ht) HG).
Qed.

Theorem has_ty_sumrec_inr phi Gamma B C r t :
  has_ty phi (B :: Gamma) r (sumrec_inr_ty C) -> has_ty phi Gamma t B ->
  has_ty phi Gamma (tm_subst1 t r) (ty_subst1 (tinr t) C).
Proof.
  intros Hr Ht; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Ht) as HG.
  rewrite <- ty_subst1_sumrec_inr.
  exact (has_ty_subst _ _ _ _ _ _ Hr (subst_ok_one _ _ _ _ HG Ht) HG).
Qed.

(** * Examples *)

(** The left branch [var 0] at [true], in a constant motive. *)
Example sumrec_inl_right_side phi :
  has_ty phi [] (tm_subst1 ttrue (var 0)) (ty_subst1 (tinl ttrue) TBool).
Proof.
  apply (has_ty_sumrec_inl _ _ TBool); [| apply T_true, C_nil].
  apply T_var; [| apply (in_here _ TBool)].
  apply C_cons; [apply C_nil | apply W_bool, C_nil].
Qed.
