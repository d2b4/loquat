(** Inversion of [natrec] in C5, and the typing of the right side of
    its equation at a successor: when [natrec C z s (succ n)] is typed,
    so is the step at [n] and [natrec C z s n], at [C] of the successor.

    Source: Written here. The equation is C5's [E_natrec_succ]
    ([Typing.v]); the form of the inversions is C3's
    [TypingInversion.v] (CartesianCircle).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Functionality.
Import ListNotations.

(** * Inversion *)

Lemma tsucc_inv phi Gamma u X :
  has_ty phi Gamma (tsucc u) X -> has_ty phi Gamma u TNat.
Proof. intros H; remember (tsucc u) as w eqn:E; induction H; inversion E; subst; auto. Qed.

Lemma natrec_inv phi Gamma C z s n X :
  has_ty phi Gamma (natrec C z s n) X ->
  wf_ty phi (TNat :: Gamma) C /\ has_ty phi Gamma z (ty_subst1 tzero C) /\
  has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C) /\ has_ty phi Gamma n TNat.
Proof.
  intros H; remember (natrec C z s n) as w eqn:E; induction H; inversion E; subst; auto.
Qed.

(** * The equation at a successor *)

Lemma ty_subst_natrec_step_inst a n C :
  ty_subst (scons a (scons n var)) (natrec_step_ty C) = ty_subst1 (tsucc n) C.
Proof.
  unfold natrec_step_ty, ty_subst1; rewrite ty_subst_comp.
  apply ty_subst_ext; intros [|m]; reflexivity.
Qed.

Lemma subst_ok_natrec_step phi Gamma C a n :
  wf_ctx phi Gamma -> has_ty phi Gamma a (ty_subst1 n C) -> has_ty phi Gamma n TNat ->
  subst_ok phi (scons a (scons n var)) (C :: TNat :: Gamma) Gamma.
Proof.
  intros HG Ha Hn m B Hm; inversion Hm; subst; simpl.
  - rewrite ty_subst_ren; unfold ty_subst1 in Ha.
    rewrite (ty_subst_ext _ _ (scons n var)) by (now intros [|k]); exact Ha.
  - inversion H3; subst; simpl.
    + exact Hn.
    + rewrite !ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id by reflexivity.
      now apply T_var.
Qed.

Theorem has_ty_natrec_succ phi Gamma C z s n X :
  wf_ctx phi Gamma -> has_ty phi Gamma (natrec C z s (tsucc n)) X ->
  has_ty phi Gamma (tm_subst (scons (natrec C z s n) (scons n var)) s)
    (ty_subst1 (tsucc n) C).
Proof.
  intros HG H; destruct (natrec_inv _ _ _ _ _ _ _ H) as (HC & Hz & Hs & Hs1).
  pose proof (tsucc_inv _ _ _ _ Hs1) as Hn.
  pose proof (T_natrec _ _ _ _ _ _ HC Hz Hs Hn) as Hr.
  pose proof (has_ty_subst _ _ _ _ _ _ Hs (subst_ok_natrec_step _ _ _ _ _ HG Hr Hn) HG) as Ht.
  now rewrite ty_subst_natrec_step_inst in Ht.
Qed.

(** * Examples *)

(** The step of [natrec] in the type of naturals is typed at a successor. *)
Example natrec_succ_nat phi :
  wf_ctx phi [] ->
  has_ty phi [] (tm_subst (scons (natrec TNat tzero (tsucc (var 0)) tzero) (scons tzero var))
                   (tsucc (var 0))) (ty_subst1 (tsucc tzero) TNat).
Proof.
  intros HG; apply (has_ty_natrec_succ _ _ _ _ _ _ TNat HG).
  assert (HN : wf_ctx phi [TNat]) by (apply C_cons; [exact HG | now apply W_nat]).
  apply T_natrec; [now apply W_nat | now apply T_zero |  | now apply T_succ, T_zero].
  simpl; apply T_succ; apply T_var; [| apply in_here].
  apply C_cons; [exact HN | now apply W_nat].
Qed.
