(** The right sides of the congruence rules of C5's eliminators: when
    the parts of [natrec], [sumrec] and J are equal, the eliminator of
    the right-hand parts has the type of the left side. Used by
    [Presupposition.v].

    Source: Written here. The rules are C5's [E_natrec], [E_sumrec] and
    [E_idJ] ([Typing.v]); the form follows the case of [E_if] in C4's
    [Presupposition.v] (CartesianUniverses).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export TransportTyping NatrecTyping SumTyping.
From Loquat.CartesianTarget Require Import Inversion TypingInversion EquivTyping.
Import ListNotations.

(** * Motives *)

(** A motive and its argument, both replaced by equals. *)
Lemma ty_eq_motive phi Gamma B C C' u u' :
  wf_ctx phi Gamma -> ty_eq phi (B :: Gamma) C C' -> wf_ty phi (B :: Gamma) C' ->
  has_ty phi Gamma u B -> tm_eq phi Gamma u u' B ->
  ty_eq phi Gamma (ty_subst1 u' C') (ty_subst1 u C).
Proof.
  intros HG HC HC' Hu E; apply TE_trans with (ty_subst1 u C').
  - exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HC' Hu E)).
  - exact (TE_sym _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ HG HC Hu)).
Qed.

(** * [natrec] *)

Lemma subst_ok_natrec_shift phi Gamma C :
  wf_ctx phi (C :: TNat :: Gamma) ->
  subst_ok phi (scons (tsucc (var 1)) (fun n => var (S (S n)))) (TNat :: Gamma) (C :: TNat :: Gamma).
Proof.
  intros HD n B Hn; inversion Hn; subst; cbn [scons].
  - cbn; apply T_succ, T_var; [exact HD |].
    change TNat with (ty_ren S (ty_ren S TNat)) at 2; apply in_there, in_here.
  - rewrite ty_subst_ren; cbn [scons].
    rewrite (ty_subst_var_ren (fun n => S (S n))), <- ty_ren_comp.
    apply T_var; [exact HD | apply in_there, in_there, H3].
Qed.

Lemma ty_eq_natrec_step phi Gamma C C0 C' :
  wf_ctx phi (C0 :: TNat :: Gamma) -> ty_eq phi (TNat :: Gamma) C C' ->
  ty_eq phi (C0 :: TNat :: Gamma) (natrec_step_ty C) (natrec_step_ty C').
Proof. intros HD H; exact (ty_eq_subst _ _ _ _ _ _ H (subst_ok_natrec_shift _ _ _ HD) HD). Qed.

Theorem has_ty_natrec_eq phi Gamma C C' z' s' n n' :
  wf_ctx phi Gamma -> ty_eq phi (TNat :: Gamma) C C' -> wf_ty phi (TNat :: Gamma) C' ->
  has_ty phi Gamma z' (ty_subst1 tzero C) -> has_ty phi (C :: TNat :: Gamma) s' (natrec_step_ty C) ->
  has_ty phi Gamma n TNat -> tm_eq phi Gamma n n' TNat -> has_ty phi Gamma n' TNat ->
  has_ty phi Gamma (natrec C' z' s' n') (ty_subst1 n C).
Proof.
  intros HG HCC' HC' Hz Hs Hn E Hn'.
  pose proof (C_cons _ _ _ HG (W_nat _ _ HG)) as HG1.
  pose proof (C_cons _ _ _ HG1 HC') as HD.
  apply T_conv with (ty_subst1 n' C'); [| exact (ty_eq_motive _ _ TNat _ _ _ _ HG HCC' HC' Hn E)].
  apply T_natrec; [exact HC' | | | exact Hn'].
  - apply T_conv with (ty_subst1 tzero C); [exact Hz |].
    exact (ty_eq_subst1 _ _ _ _ _ _ HG HCC' (T_zero _ _ HG)).
  - apply T_conv with (natrec_step_ty C).
    + exact (has_ty_binder _ _ _ _ HG1 HC' (TE_sym _ _ _ _ HCC') _ _ Hs).
    + exact (ty_eq_natrec_step _ _ _ _ _ HD HCC').
Qed.

(** * [sumrec] *)

Lemma subst_ok_sumrec_inl phi Gamma A B :
  wf_ctx phi (A :: Gamma) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  subst_ok phi (scons (tinl (var 0)) (fun n => var (S n))) (TSum A B :: Gamma) (A :: Gamma).
Proof.
  intros HD HA HB n X Hn; inversion Hn; subst; cbn [scons].
  - rewrite ty_subst_ren; cbn [scons]; rewrite ty_subst_var_ren; cbn [ty_ren].
    apply T_inl; [exact (wf_ty_weaken _ _ _ _ HA HD) | exact (wf_ty_weaken _ _ _ _ HB HD) |].
    apply T_var; [exact HD | apply in_here].
  - rewrite ty_subst_ren; cbn [scons]; rewrite ty_subst_var_ren.
    apply T_var; [exact HD | apply in_there, H3].
Qed.

Lemma subst_ok_sumrec_inr phi Gamma A B :
  wf_ctx phi (B :: Gamma) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  subst_ok phi (scons (tinr (var 0)) (fun n => var (S n))) (TSum A B :: Gamma) (B :: Gamma).
Proof.
  intros HD HA HB n X Hn; inversion Hn; subst; cbn [scons].
  - rewrite ty_subst_ren; cbn [scons]; rewrite ty_subst_var_ren; cbn [ty_ren].
    apply T_inr; [exact (wf_ty_weaken _ _ _ _ HA HD) | exact (wf_ty_weaken _ _ _ _ HB HD) |].
    apply T_var; [exact HD | apply in_here].
  - rewrite ty_subst_ren; cbn [scons]; rewrite ty_subst_var_ren.
    apply T_var; [exact HD | apply in_there, H3].
Qed.

Theorem has_ty_sumrec_eq phi Gamma A B C C' l' r' s s' :
  wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  ty_eq phi (TSum A B :: Gamma) C C' -> wf_ty phi (TSum A B :: Gamma) C' ->
  has_ty phi (A :: Gamma) l' (sumrec_inl_ty C) -> has_ty phi (B :: Gamma) r' (sumrec_inr_ty C) ->
  has_ty phi Gamma s (TSum A B) -> tm_eq phi Gamma s s' (TSum A B) -> has_ty phi Gamma s' (TSum A B) ->
  has_ty phi Gamma (sumrec C' l' r' s') (ty_subst1 s C).
Proof.
  intros HG HA HB HCC' HC' Hl Hr Hs E Hs'.
  pose proof (C_cons _ _ _ HG HA) as HGA; pose proof (C_cons _ _ _ HG HB) as HGB.
  apply T_conv with (ty_subst1 s' C');
    [| exact (ty_eq_motive _ _ (TSum A B) _ _ _ _ HG HCC' HC' Hs E)].
  apply (T_sumrec _ _ A B); [exact HC' | exact HA | exact HB | | | exact Hs'].
  - apply T_conv with (sumrec_inl_ty C); [exact Hl |].
    exact (ty_eq_subst _ _ _ _ _ _ HCC' (subst_ok_sumrec_inl _ _ _ _ HGA HA HB) HGA).
  - apply T_conv with (sumrec_inr_ty C); [exact Hr |].
    exact (ty_eq_subst _ _ _ _ _ _ HCC' (subst_ok_sumrec_inr _ _ _ _ HGB HA HB) HGB).
Qed.

(** * J *)

Lemma ty_eq_singleton phi Gamma A A' a1 :
  wf_ctx phi Gamma -> wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> has_ty phi Gamma a1 A ->
  ty_eq phi Gamma (singleton A a1) (singleton A' a1).
Proof.
  intros HG HA E Ha1; pose proof (C_cons _ _ _ HG HA) as HD; unfold singleton.
  apply TE_sigma; [exact HA | exact E |]; apply TE_id.
  - now apply ty_eq_weaken.
  - apply Typing.E_refl, T_var; [exact HD | apply in_here].
  - now apply Typing.E_refl, has_ty_weaken.
Qed.

Lemma wf_ty_singleton phi Gamma A a1 :
  wf_ctx phi Gamma -> wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> wf_ty phi Gamma (singleton A a1).
Proof.
  intros HG HA Ha1; pose proof (C_cons _ _ _ HG HA) as HD; unfold singleton.
  apply W_sigma; [exact HA |]; apply W_id.
  - now apply wf_ty_weaken.
  - apply T_var; [exact HD | apply in_here].
  - now apply has_ty_weaken.
Qed.

Theorem has_ty_idJ_eq phi Gamma A A' a0 a1 C C' c' p p' :
  wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ty phi Gamma A' -> ty_eq phi Gamma A A' ->
  has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  wf_ty phi Gamma (singleton A a1) -> wf_ty phi (singleton A a1 :: Gamma) C ->
  wf_ty phi (singleton A a1 :: Gamma) C' -> ty_eq phi (singleton A a1 :: Gamma) C C' ->
  has_ty phi Gamma c' (ty_subst1 (pair a1 (trefl a1)) C) ->
  tm_eq phi Gamma p p' (TId A a0 a1) -> has_ty phi Gamma p (TId A a0 a1) ->
  has_ty phi Gamma p' (TId A a0 a1) ->
  has_ty phi Gamma (idJ A' C' c' p') (ty_subst1 (pair a0 p) C).
Proof.
  intros HG HA HA' HAA' Ha0 Ha1 HS HC HC' HCC' Hc Ep Hp Hp'.
  pose proof (T_conv _ _ _ _ _ Ha1 HAA') as Ha1'.
  pose proof (ty_eq_singleton _ _ _ _ _ HG HA HAA' Ha1) as HSS.
  pose proof (wf_ty_singleton _ _ _ _ HG HA' Ha1') as HS'.
  destruct (wf_sigma_inv _ _ _ _ HS) as [_ HF].
  assert (Hu : has_ty phi Gamma (pair a1 (trefl a1)) (singleton A a1)).
  { apply has_ty_pair_singleton; [exact HS | exact Ha1 | now apply has_ty_trefl]. }
  apply T_conv with (ty_subst1 (pair a0 p') C').
  - apply (T_idJ _ _ A' a0 a1 C' c' p'); [ | exact HA' | exact HS' | | |
      exact (W_id _ _ _ _ _ HA' (T_conv _ _ _ _ _ Ha0 HAA') Ha1')].
    + apply T_conv with (TId A a0 a1); [exact Hp' |].
      apply TE_id; [exact HAA' | apply Typing.E_refl, Ha0 | apply Typing.E_refl, Ha1].
    + exact (wf_ty_binder _ _ _ _ HG HS' (TE_sym _ _ _ _ HSS) _ HC').
    + apply T_conv with (ty_subst1 (pair a1 (trefl a1)) C); [exact Hc |].
      exact (ty_eq_subst1 _ _ _ _ _ _ HG HCC' Hu).
  - apply (ty_eq_motive _ _ (singleton A a1)); [exact HG | exact HCC' | exact HC' | | ].
    + exact (has_ty_pair_singleton _ _ _ _ _ _ HS Ha0 Hp).
    + unfold singleton; apply E_pair; [exact HA | exact HF | apply Typing.E_refl, Ha0 |].
      rewrite singleton_fam_subst; exact Ep.
Qed.

(** * Examples *)

(** Equal indices of [natrec], at a constant motive. *)
Example natrec_eq_refl phi :
  has_ty phi [] (natrec TNat tzero (var 0) tzero) (ty_subst1 tzero TNat).
Proof.
  assert (Hc : wf_ctx phi [TNat]) by (apply C_cons; [apply C_nil | apply W_nat, C_nil]).
  assert (Hc2 : wf_ctx phi [TNat; TNat]) by (apply C_cons; [exact Hc | apply W_nat, Hc]).
  assert (Hz : has_ty phi [] tzero TNat) by (apply T_zero, C_nil).
  apply (has_ty_natrec_eq _ _ TNat TNat tzero (var 0) tzero tzero);
    [apply C_nil | apply TE_refl, W_nat, Hc | apply W_nat, Hc | exact Hz | | exact Hz
    | apply Typing.E_refl, Hz | exact Hz].
  apply T_var; [exact Hc2 | apply (in_here _ TNat)].
Qed.
