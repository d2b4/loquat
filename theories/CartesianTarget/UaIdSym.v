(** Part (t5a) of docs/plans/d4-d5-cons.md, in C5: the symmetry of
    identity types, an element [q] of [Id A a0 a1] reversed to one of
    [Id A a1 a0] by J at the motive [Id A a1 (fst x)] over the
    singleton ([id_sym], [id_sym_typed]), its renaming and substitution
    ([id_sym_ren], [id_sym_subst]), with its congruence at both
    its arguments ([id_sym_cong], from [trefl]'s, [trefl_eq]) and at
    its element alone ([id_sym_eq]), and J's computation, [trefl a1]
    reversed being [trefl a1] ([id_sym_trefl]). The translation of D5 into C5 exchanges
    the ends of identity types, and the parts after this one read C5's
    proof of univalence through it.

    Source: Written here, following The Univalent Foundations Program,
    Homotopy Type Theory: Univalent Foundations of Mathematics, first
    edition, Lemma 2.1.1 (p. 62), the inverse of a path, by induction,
    with [refl⁻¹ ≡ refl]. Difference: C5's J, as its Typing.v takes it
    from Angiuli et al. (MSCS 31, 2021, §2.16), has its motive over the
    singleton type [Σ x, Id x a1], so the motive is read at [fst x], as
    in UaPathId.v.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition TransportTyping ElimEqTyping IdentityLaws.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * The motive *)

(** J's motive over the singleton [Σ (x : A), Id A x a1]: [Id A a1 (fst x)]. *)
Definition sym_motive (A : ty) (a1 : tm) : ty :=
  TId (ty_ren S A) (tm_ren S a1) (fst (var 0)).

Lemma sym_motive_subst1 A a1 u :
  ty_subst1 u (sym_motive A a1) = TId A a1 (fst u).
Proof.
  unfold sym_motive, ty_ren, tm_ren, var, fst, ty_subst1, ty_subst.
  cbn [Syntax.ty_subst Syntax.tm_subst].
  unfold Syntax.ty_subst1; cbn [Syntax.ty_subst Syntax.tm_subst].
  change (Syntax.ty_subst (Syntax.scons u Syntax.var) (Syntax.ty_ren S A)) with (ty_subst1 u (ty_ren S A)).
  change (Syntax.tm_subst (Syntax.scons u Syntax.var) (Syntax.tm_ren S a1)) with (tm_subst1 u (tm_ren S a1)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

Lemma sym_motive_subst_up tau A a1 :
  ty_subst (up tau) (sym_motive A a1) = sym_motive (ty_subst tau A) (tm_subst tau a1).
Proof.
  unfold sym_motive, ty_ren, tm_ren, var, fst, ty_subst, tm_subst.
  cbn [Syntax.ty_subst Syntax.tm_subst].
  change (Syntax.ty_subst (up tau) (Syntax.ty_ren S A)) with (ty_subst (up tau) (ty_ren S A)).
  change (Syntax.tm_subst (up tau) (Syntax.tm_ren S a1)) with (tm_subst (up tau) (tm_ren S a1)).
  rewrite ty_subst_up_shift, tm_subst_up_shift; reflexivity.
Qed.

Lemma sym_motive_ren_up xi A a1 :
  ty_ren (up_ren xi) (sym_motive A a1) = sym_motive (ty_ren xi A) (tm_ren xi a1).
Proof.
  unfold sym_motive.
  transitivity (TId (ty_ren (up_ren xi) (ty_ren S A)) (tm_ren (up_ren xi) (tm_ren S a1)) (fst (var 0)));
    [reflexivity |].
  now rewrite ty_ren_up_shift, tm_ren_up_shift.
Qed.

Lemma sym_motive_wf phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  wf_ty phi (singleton A a1 :: Gamma) (sym_motive A a1).
Proof.
  intros HA Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  assert (HC1 : wf_ctx phi (singleton A a1 :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HS]).
  assert (HA1 : wf_ty phi (singleton A a1 :: Gamma) (ty_ren S A)) by exact (wf_ty_weaken _ _ _ _ HA HC1).
  apply Typing.W_id; [exact HA1 | exact (has_ty_weaken _ _ _ _ _ Ha1 HC1) |].
  assert (Hv : has_ty phi (singleton A a1 :: Gamma) (var 0) (ty_ren S (singleton A a1)))
    by (apply Typing.T_var; [exact HC1 | constructor]).
  exact (Typing.T_fst _ _ _ _ _ Hv).
Qed.

(** The motive at [(a1, trefl a1)] is [Id A a1 a1]. *)
Lemma sym_motive_refl_eq phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  ty_eq phi Gamma (TId A a1 a1) (ty_subst1 (pair a1 (trefl a1)) (sym_motive A a1)).
Proof.
  intros HA Ha1; rewrite sym_motive_subst1.
  apply Typing.TE_id; [apply Typing.TE_refl, HA | apply Typing.E_refl, Ha1 |].
  apply E_sym, (singleton_fst_beta _ _ _ a1); [exact HA | exact Ha1 | exact Ha1 |].
  exact (TransportTyping.has_ty_trefl _ _ _ _ HA Ha1).
Qed.

(** The motive at [(a0, q)] is [Id A a1 a0]. *)
Lemma sym_motive_pair_eq phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A -> has_ty phi Gamma q (TId A a0 a1) ->
  ty_eq phi Gamma (ty_subst1 (pair a0 q) (sym_motive A a1)) (TId A a1 a0).
Proof.
  intros HA Ha0 Ha1 Hq; rewrite sym_motive_subst1.
  apply Typing.TE_id; [apply Typing.TE_refl, HA | apply Typing.E_refl, Ha1 |].
  exact (singleton_fst_beta _ _ _ a1 _ _ HA Ha1 Ha0 Hq).
Qed.

(** J's base, [trefl a1], at the motive's type there. *)
Lemma sym_motive_base_typed phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma (trefl a1) (ty_subst1 (pair a1 (trefl a1)) (sym_motive A a1)).
Proof.
  intros HA Ha1; apply (Typing.T_conv _ _ _ (TId A a1 a1)); [| exact (sym_motive_refl_eq _ _ _ _ HA Ha1)].
  exact (TransportTyping.has_ty_trefl _ _ _ _ HA Ha1).
Qed.

(** * The symmetry *)

(** [q : Id A a0 a1] reversed, by J. *)
Definition id_sym (A : ty) (a1 q : tm) : tm := idJ A (sym_motive A a1) (trefl a1) q.

Lemma id_sym_subst tau A a1 q :
  tm_subst tau (id_sym A a1 q) = id_sym (ty_subst tau A) (tm_subst tau a1) (tm_subst tau q).
Proof.
  unfold id_sym, tm_subst at 1; cbn [Syntax.tm_subst].
  rewrite sym_motive_subst_up; unfold trefl, KanEquations.trefl; cbn [Syntax.tm_subst].
  rewrite tm_subst_dshift; reflexivity.
Qed.

Lemma id_sym_ren xi A a1 q :
  tm_ren xi (id_sym A a1 q) = id_sym (ty_ren xi A) (tm_ren xi a1) (tm_ren xi q).
Proof.
  unfold id_sym.
  transitivity (idJ (ty_ren xi A) (ty_ren (up_ren xi) (sym_motive A a1)) (tm_ren xi (trefl a1)) (tm_ren xi q));
    [reflexivity |].
  now rewrite sym_motive_ren_up, IdentityLaws.tm_ren_trefl.
Qed.

Theorem id_sym_typed phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma q (TId A a0 a1) ->
  has_ty phi Gamma (id_sym A a1 q) (TId A a1 a0).
Proof.
  intros HA Ha0 Ha1 Hq.
  pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha0) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  apply (Typing.T_conv _ _ _ (ty_subst1 (pair a0 q) (sym_motive A a1))); [| exact (sym_motive_pair_eq _ _ _ _ _ _ HA Ha0 Ha1 Hq)].
  apply (Typing.T_idJ _ _ _ _ a1); [exact Hq | exact HA | exact HS | exact (sym_motive_wf _ _ _ _ HA Ha1) | | apply Typing.W_id; assumption].
  exact (sym_motive_base_typed _ _ _ _ HA Ha1).
Qed.

(** * Congruence *)

(** [trefl] at equal elements. *)
Lemma trefl_eq phi Gamma A a a' :
  wf_ty phi Gamma A -> has_ty phi Gamma a A -> tm_eq phi Gamma a a' A ->
  tm_eq phi Gamma (trefl a) (trefl a') (TId A a a).
Proof.
  intros HA Ha E.
  pose proof (TransportTyping.refl_path_typed _ _ _ _ _ HA Ha (Typing.E_refl _ _ _ _ Ha)) as Hr.
  pose proof (TransportTyping.has_ty_trefl _ _ _ _ HA Ha) as Ht.
  unfold trefl, KanEquations.trefl in Ht |- *.
  apply Typing.E_idpair; [exact Ht | split; apply CartesianInterval_Conj.Entailment.E_refl | |].
  - apply Typing.E_plam; [exact Hr |].
    exact (ScontrData.tm_eq_dshift _ _ _ _ _ E).
  - apply Typing.E_refl; eapply has_ty_incl; [exact Hr | intros ? ?; now right].
Qed.

(** [id_sym] at equal ends and equal elements. *)
Lemma id_sym_cong phi Gamma A a0 a1 a1' q q' :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma a1 a1' A -> tm_eq phi Gamma q q' (TId A a0 a1) ->
  tm_eq phi Gamma (id_sym A a1 q) (id_sym A a1' q') (TId A a1 a0).
Proof.
  intros HA Ha0 Ha1 E1 E; destruct (Presupposition.tm_eq_has_ty _ _ _ _ _ E) as [Hq _].
  pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  assert (HC1 : wf_ctx phi (singleton A a1 :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HS]).
  apply (Typing.E_conv _ _ _ _ (ty_subst1 (pair a0 q) (sym_motive A a1)));
    [| exact (sym_motive_pair_eq _ _ _ _ _ _ HA Ha0 Ha1 Hq)].
  apply (Typing.E_idJ _ _ _ _ _ a1); [apply Typing.TE_refl, HA | exact E | exact HS | |].
  - assert (Hv : has_ty phi (singleton A a1 :: Gamma) (var 0) (ty_ren S (singleton A a1)))
      by (apply Typing.T_var; [exact HC1 | constructor]).
    unfold sym_motive; apply Typing.TE_id;
      [apply Typing.TE_refl, (wf_ty_weaken _ _ _ _ HA HC1) | | apply Typing.E_refl, (Typing.T_fst _ _ _ _ _ Hv)].
    exact (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ _) HC1 E1).
  - apply (Typing.E_conv _ _ _ _ (TId A a1 a1)); [exact (trefl_eq _ _ _ _ _ HA Ha1 E1) |].
    exact (sym_motive_refl_eq _ _ _ _ HA Ha1).
Qed.

Lemma id_sym_eq phi Gamma A a0 a1 q q' :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma q q' (TId A a0 a1) ->
  tm_eq phi Gamma (id_sym A a1 q) (id_sym A a1 q') (TId A a1 a0).
Proof.
  intros HA Ha0 Ha1 E; exact (id_sym_cong _ _ _ _ _ _ _ _ HA Ha0 Ha1 (Typing.E_refl _ _ _ _ Ha1) E).
Qed.

(** J's computation: [trefl a1] reversed is [trefl a1]. *)
Theorem id_sym_trefl phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma (id_sym A a1 (trefl a1)) (trefl a1) (TId A a1 a1).
Proof.
  intros HA Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  apply (Typing.E_conv _ _ _ _ _ _ (TransportTyping.idJ_trefl _ _ _ _ _ _ HA Ha1 HS (sym_motive_wf _ _ _ _ HA Ha1)
    (sym_motive_base_typed _ _ _ _ HA Ha1))).
  apply TE_sym, sym_motive_refl_eq; assumption.
Qed.
