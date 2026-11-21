(** Part (t5b) of docs/plans/d4-d5-cons.md, in C5, its first piece:
    UaIdSym.v's [id_sym] after itself joined to the identity by a path
    ([id_sym_sym], [id_sym_sym_typed]), by J from the constant path at
    [trefl a1]; [id_sym] along a path ([id_sym_path],
    [id_sym_path_typed]), as UaPathRound.v's [ap] of [id_sym] as a
    function; and [id_sym]'s congruence at both its arguments
    ([id_sym_cong]).

    Source: Written here, following The Univalent Foundations Program,
    Homotopy Type Theory: Univalent Foundations of Mathematics, first
    edition, Lemma 2.1.4 (iii) (p. 66), [(p⁻¹)⁻¹ = p] by induction on
    [p], and Lemma 2.2.1 (p. 71), a function applied to an identity.
    Differences: the book's [(p⁻¹)⁻¹ = p] is an identity, and here it is
    a path of C5's path type over [Id A a0 a1]; the function is applied
    along a path of C5's path type, not to an identity; C5's J has its
    motive over the singleton type [Σ x, Id x a1], as in UaIdSym.v.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId UaIdRound UaIdSym UaPathRound.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition TransportTyping ElimEqTyping
  TypingLaws ScontrTyping ScontrData.
From Loquat Require CartesianInterval_Conj.Entailment.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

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

(** * [id_sym] along a path *)

(** [id_sym] as a function of the element of the identity type. *)
Definition sym_fun (A : ty) (a1 : tm) : tm := lam (id_sym (ty_ren S A) (tm_ren S a1) (var 0)).

Lemma sym_fun_body_typed phi Gamma A a0 a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi (TId A a0 a1 :: Gamma) (id_sym (ty_ren S A) (tm_ren S a1) (var 0)) (ty_ren S (TId A a1 a0)).
Proof.
  intros HA Ha0 Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HG.
  assert (HC : wf_ctx phi (TId A a0 a1 :: Gamma))
    by (apply Typing.C_cons; [exact HG | apply Typing.W_id; assumption]).
  pose proof (wf_ty_weaken _ _ _ _ HA HC) as HA1.
  assert (Hv : has_ty phi (TId A a0 a1 :: Gamma) (var 0) (TId (ty_ren S A) (tm_ren S a0) (tm_ren S a1)))
    by (change (TId (ty_ren S A) (tm_ren S a0) (tm_ren S a1)) with (ty_ren S (TId A a0 a1));
        apply Typing.T_var; [exact HC | constructor]).
  exact (id_sym_typed _ _ _ _ _ _ HA1 (has_ty_weaken _ _ _ _ _ Ha0 HC) (has_ty_weaken _ _ _ _ _ Ha1 HC) Hv).
Qed.

Lemma sym_fun_typed phi Gamma A a0 a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma (sym_fun A a1) (TPi (TId A a0 a1) (ty_ren S (TId A a1 a0))).
Proof.
  intros HA Ha0 Ha1; pose proof (sym_fun_body_typed _ _ _ _ _ HA Ha0 Ha1) as H.
  apply T_lam; [apply Typing.W_id; assumption | exact (Presupposition.has_ty_wf_ty _ _ _ _ H) | exact H].
Qed.

Lemma sym_fun_beta phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A -> has_ty phi Gamma q (TId A a0 a1) ->
  tm_eq phi Gamma (app (sym_fun A a1) q) (id_sym A a1 q) (TId A a1 a0).
Proof.
  intros HA Ha0 Ha1 Hq; pose proof (sym_fun_body_typed _ _ _ _ _ HA Ha0 Ha1) as H.
  pose proof (E_app_beta _ _ _ _ _ _ (Typing.W_id _ _ _ _ _ HA Ha0 Ha1) H Hq) as E.
  rewrite ty_subst1_shift in E; unfold Syntax.tm_subst1 in E.
  change (Syntax.tm_subst (Syntax.scons q Syntax.var) (id_sym (ty_ren S A) (tm_ren S a1) (var 0)))
    with (tm_subst (Syntax.scons q Syntax.var) (id_sym (ty_ren S A) (tm_ren S a1) (var 0))) in E.
  rewrite id_sym_subst in E.
  change (ty_subst (Syntax.scons q Syntax.var) (ty_ren S A)) with (ty_subst1 q (ty_ren S A)) in E.
  change (tm_subst (Syntax.scons q Syntax.var) (tm_ren S a1)) with (tm_subst1 q (tm_ren S a1)) in E.
  rewrite ty_subst1_shift, tm_subst1_shift in E; exact E.
Qed.

(** A path [L] from [q] to [q'] in [Id A a0 a1], reversed pointwise. *)
Definition id_sym_path (A : ty) (a1 L : tm) : tm := ap (sym_fun A a1) L.

Theorem id_sym_path_typed phi Gamma A a0 a1 q q' L :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma q (TId A a0 a1) -> has_ty phi Gamma q' (TId A a0 a1) ->
  has_ty phi Gamma L (TPath (ty_dshift (TId A a0 a1)) q q') ->
  has_ty phi Gamma (id_sym_path A a1 L) (TPath (ty_dshift (TId A a1 a0)) (id_sym A a1 q) (id_sym A a1 q')).
Proof.
  intros HA Ha0 Ha1 Hq Hq' HL.
  assert (HI : wf_ty phi Gamma (TId A a1 a0)) by (apply Typing.W_id; assumption).
  pose proof (ap_typed _ _ _ _ _ _ _ _ HI (sym_fun_typed _ _ _ _ _ HA Ha0 Ha1) HL) as H.
  apply (Typing.T_conv _ _ _ _ _ H).
  apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HI | |].
  - exact (sym_fun_beta _ _ _ _ _ _ HA Ha0 Ha1 Hq).
  - exact (sym_fun_beta _ _ _ _ _ _ HA Ha0 Ha1 Hq').
Qed.

(** * [id_sym] after itself *)

(** The motive, over the singleton [Σ (x : A), Id A x a1]: [Path (Id A
    (fst x) a1) (id_sym (id_sym (snd x))) (snd x)]. *)
Definition symsym_motive (A : ty) (a1 : tm) : ty :=
  TPath (ty_dshift (TId (ty_ren S A) (fst (var 0)) (tm_ren S a1)))
    (id_sym (ty_ren S A) (fst (var 0)) (id_sym (ty_ren S A) (tm_ren S a1) (snd (var 0)))) (snd (var 0)).

Lemma symsym_motive_subst1 A a1 u :
  ty_subst1 u (symsym_motive A a1) =
  TPath (ty_dshift (TId A (fst u) a1)) (id_sym A (fst u) (id_sym A a1 (snd u))) (snd u).
Proof.
  unfold symsym_motive, TPath, ty_dshift, fst, snd, var, tm_ren, ty_ren, ty_subst1, Syntax.ty_subst1.
  cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite ty_subst_dshift.
  change (Syntax.ty_subst (Syntax.scons u Syntax.var) (TId (Syntax.ty_ren S A) (Syntax.fst (Syntax.var 0)) (Syntax.tm_ren S a1)))
    with (TId (ty_subst1 u (ty_ren S A)) (fst u) (tm_subst1 u (tm_ren S a1))).
  change (Syntax.tm_subst (Syntax.scons u Syntax.var) (id_sym (Syntax.ty_ren S A) (Syntax.fst (Syntax.var 0))
      (id_sym (Syntax.ty_ren S A) (Syntax.tm_ren S a1) (Syntax.snd (Syntax.var 0)))))
    with (tm_subst (Syntax.scons u Syntax.var) (id_sym (ty_ren S A) (fst (var 0))
      (id_sym (ty_ren S A) (tm_ren S a1) (snd (var 0))))).
  rewrite !id_sym_subst.
  change (ty_subst (Syntax.scons u Syntax.var) (ty_ren S A)) with (ty_subst1 u (ty_ren S A)).
  change (tm_subst (Syntax.scons u Syntax.var) (tm_ren S a1)) with (tm_subst1 u (tm_ren S a1)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

(** The two sides of the motive's type, at equal arguments. *)
Lemma symsym_ty_eq phi Gamma A a1 u u' q q' :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma u u' A -> tm_eq phi Gamma q q' (TId A u a1) ->
  ty_eq phi Gamma (TPath (ty_dshift (TId A u a1)) (id_sym A u (id_sym A a1 q)) q)
    (TPath (ty_dshift (TId A u' a1)) (id_sym A u' (id_sym A a1 q')) q').
Proof.
  intros HA Ha1 Hu Eu Eq.
  apply Typing.TE_path; rewrite ?ty_dsubst1_shift.
  - apply ty_eq_dshift, Typing.TE_id; [apply Typing.TE_refl, HA | exact Eu | apply Typing.E_refl, Ha1].
  - apply (id_sym_cong _ _ _ a1); [exact HA | exact Ha1 | exact Hu | exact Eu |].
    exact (id_sym_eq _ _ _ _ _ _ _ HA Hu Ha1 Eq).
  - exact Eq.
Qed.

Lemma symsym_motive_wf phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  wf_ty phi (singleton A a1 :: Gamma) (symsym_motive A a1).
Proof.
  intros HA Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HG.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HG HA Ha1) as HS.
  assert (HC1 : wf_ctx phi (singleton A a1 :: Gamma)) by (apply Typing.C_cons; [exact HG | exact HS]).
  pose proof (wf_ty_weaken _ _ _ _ HA HC1) as HA1.
  pose proof (has_ty_weaken _ _ _ _ _ Ha1 HC1) as Ha11.
  assert (Hv : has_ty phi (singleton A a1 :: Gamma) (var 0) (singleton (ty_ren S A) (tm_ren S a1)))
    by (rewrite <- TypingLaws.ty_ren_singleton; apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (Typing.T_fst _ _ _ _ _ Hv) as Hf.
  pose proof (Typing.T_snd _ _ _ _ _ Hv) as Hs; rewrite ScontrTyping.singleton_fam_subst in Hs.
  pose proof (id_sym_typed _ _ _ _ _ _ HA1 Hf Ha11 Hs) as H1.
  pose proof (id_sym_typed _ _ _ _ _ _ HA1 Ha11 Hf H1) as H2.
  assert (HI : wf_ty phi (singleton A a1 :: Gamma) (TId (ty_ren S A) (fst (var 0)) (tm_ren S a1)))
    by (apply Typing.W_id; assumption).
  unfold symsym_motive; apply Typing.W_path; [exact (wf_ty_dshift _ _ _ HI) | |];
    rewrite ty_dsubst1_shift; assumption.
Qed.

(** [id_sym] after itself is joined to the identity, by J from the
    constant path at [trefl a1]. *)
Definition id_sym_sym (A : ty) (a1 q : tm) : tm :=
  idJ A (symsym_motive A a1) (plam (tm_dshift (trefl a1))) q.

Theorem id_sym_sym_typed phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma q (TId A a0 a1) ->
  has_ty phi Gamma (id_sym_sym A a1 q) (TPath (ty_dshift (TId A a0 a1)) (id_sym A a0 (id_sym A a1 q)) q).
Proof.
  intros HA Ha0 Ha1 Hq; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HG.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HG HA Ha1) as HS.
  pose proof (TransportTyping.has_ty_trefl _ _ _ _ HA Ha1) as Ht.
  assert (HI : wf_ty phi Gamma (TId A a1 a1)) by (apply Typing.W_id; assumption).
  assert (Hc : has_ty phi Gamma (plam (tm_dshift (trefl a1)))
      (ty_subst1 (pair a1 (trefl a1)) (symsym_motive A a1))).
  { rewrite symsym_motive_subst1.
    destruct (singleton_pair_parts _ _ _ _ _ _ HA Ha1 Ha1 Ht) as [Hs Es].
    pose proof (singleton_fst_beta _ _ _ _ _ _ HA Ha1 Ha1 Ht) as Ef.
    pose proof (TransportTyping.refl_path_typed _ _ _ _ _ HI Ht (Typing.E_refl _ _ _ _ Ht)) as Hr.
    apply (Typing.T_conv _ _ _ _ _ Hr).
    apply (TE_trans _ _ _ (TPath (ty_dshift (TId A a1 a1)) (id_sym A a1 (id_sym A a1 (trefl a1))) (trefl a1))).
    - apply Typing.TE_path; rewrite ?ty_dsubst1_shift;
        [apply Typing.TE_refl, wf_ty_dshift, HI | | apply Typing.E_refl, Ht].
      apply E_sym; eapply E_trans.
      + apply id_sym_eq; [exact HA | exact Ha1 | exact Ha1 | exact (id_sym_trefl _ _ _ _ HA Ha1)].
      + exact (id_sym_trefl _ _ _ _ HA Ha1).
    - apply symsym_ty_eq; [exact HA | exact Ha1 | exact Ha1 | apply E_sym, Ef |].
      apply (Typing.E_conv _ _ _ _ (TId A (fst (pair a1 (trefl a1))) a1)); [apply E_sym, Es |].
      apply Typing.TE_id; [apply Typing.TE_refl, HA | exact Ef | apply Typing.E_refl, Ha1]. }
  pose proof (Typing.T_idJ _ _ _ _ _ _ _ _ Hq HA HS (symsym_motive_wf _ _ _ _ HA Ha1) Hc
    (Typing.W_id _ _ _ _ _ HA Ha0 Ha1)) as HJ.
  rewrite symsym_motive_subst1 in HJ.
  destruct (singleton_pair_parts _ _ _ _ _ _ HA Ha1 Ha0 Hq) as [Hs Es].
  pose proof (singleton_fst_beta _ _ _ _ _ _ HA Ha1 Ha0 Hq) as Ef.
  apply (Typing.T_conv _ _ _ _ _ HJ).
  apply symsym_ty_eq; [exact HA | exact Ha1 | exact (proj1 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ef)) | exact Ef | exact Es].
Qed.
