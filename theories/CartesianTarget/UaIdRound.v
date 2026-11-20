(** Part (u5b1) of docs/plans/d4-d5-cons.md, in C5: an element [q] of
    an identity type is joined to [path_to_id (id_to_path q)] by a path
    in the identity type ([id_round], [id_round_typed]). By J at the
    motive [Path (Id A x a1) (path_to_id (id_to_path y)) y] over the
    singleton [(x, y)] ([round_motive]), from the line
    [i ↦ idpair (i = 1) refl] ([trefl_line]) between [path_to_id refl] and
    [trefl a1] ([id_line_typed]), with [id_to_path (trefl a1)] the
    constant path by J's computation ([id_to_path_trefl]); and the
    congruences of [path_to_id] and [id_to_path].

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §9.1 (p. 24): the identity type's
    elements [(ω, φ)], a path marked constant where [φ] holds, which
    here gives the line [(refl, i = 1)] from [(refl, ⊥)] to
    [(refl, ⊤)]; and J's equation at [refl] in C5's Typing.v, from
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, MSCS 31, 2021,
    published version, §2.16 (p. 454).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition TransportTyping ElimEqTyping
  TypingLaws IdentitySquare.
From Loquat Require CartesianInterval_Conj.CofEquality CartesianInterval_Conj.Entailment.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * Congruences, and [id_to_path] at [trefl] *)

Lemma id_to_path_eq phi Gamma A a0 a1 q q' :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma q q' (TId A a0 a1) ->
  tm_eq phi Gamma (id_to_path A a1 q) (id_to_path A a1 q') (TPath (ty_dshift A) a0 a1).
Proof.
  intros HA Ha0 Ha1 E; destruct (Presupposition.tm_eq_has_ty _ _ _ _ _ E) as [Hq _].
  pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  apply (Typing.E_conv _ _ _ _ (ty_subst1 (pair a0 q) (path_motive A a1)));
    [| exact (path_motive_pair_eq _ _ _ _ _ _ HA Ha0 Ha1 Hq)].
  apply (Typing.E_idJ _ _ _ _ _ a1); [apply Typing.TE_refl, HA | exact E | exact HS
    | apply Typing.TE_refl, (path_motive_wf _ _ _ _ HA Ha1) | apply Typing.E_refl, (path_motive_base_typed _ _ _ _ HA Ha1)].
Qed.

(** J's computation at [trefl]: [id_to_path (trefl a1)] is the constant path. *)
Lemma id_to_path_trefl phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma (id_to_path A a1 (trefl a1)) (plam (tm_dshift a1)) (TPath (ty_dshift A) a1 a1).
Proof.
  intros HA Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  apply (Typing.E_conv _ _ _ _ _ _ (TransportTyping.idJ_trefl _ _ _ _ _ _ HA Ha1 HS (path_motive_wf _ _ _ _ HA Ha1)
    (path_motive_base_typed _ _ _ _ HA Ha1))).
  apply TE_sym, path_motive_refl_eq; assumption.
Qed.

Lemma path_to_id_eq phi Gamma A a0 a1 p p' :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma p p' (TPath (ty_dshift A) a0 a1) ->
  tm_eq phi Gamma (path_to_id p) (path_to_id p') (TId A a0 a1).
Proof.
  intros HA Ha0 Ha1 E; destruct (Presupposition.tm_eq_has_ty _ _ _ _ _ E) as [Hp _].
  assert (Hb : entails (cons cbot phi) cbot) by (apply E_hyp; now left).
  assert (Hi : incl phi (cons cbot phi)) by (intros ? ?; now right).
  apply Typing.E_idpair; [exact (path_to_id_typed _ _ _ _ _ _ HA Ha0 Ha1 Hp)
    | apply CartesianInterval_Conj.CofEquality.cof_eq_refl | exact E |].
  apply IdentitySquare.tm_eq_absurd; [exact Hb | exact (has_ty_incl _ _ _ _ _ Hp Hi) |].
  apply TransportTyping.refl_path_typed; [exact (wf_ty_incl _ _ _ _ HA Hi) | exact (has_ty_incl _ _ _ _ _ Ha0 Hi) |].
  apply IdentitySquare.tm_eq_absurd; [exact Hb | exact (has_ty_incl _ _ _ _ _ Ha0 Hi) | exact (has_ty_incl _ _ _ _ _ Ha1 Hi)].
Qed.

(** * The line from [path_to_id refl] to [trefl] *)

Lemma tm_dsubst1_refl r a :
  Syntax.tm_dsubst1 r (Syntax.plam (Syntax.tm_dshift (Syntax.tm_dshift a))) = Syntax.plam (Syntax.tm_dshift a).
Proof.
  unfold Syntax.tm_dsubst1; cbn [Syntax.tm_dsubst]; rewrite tm_dsubst_up_shift.
  change (Syntax.tm_dsubst (Syntax.dscons r Syntax.dvar) (Syntax.tm_dshift a)) with (tm_dsubst1 r (tm_dshift a)).
  now rewrite tm_dsubst1_shift.
Qed.

(** The line [i ↦ idpair (i = 1) refl] from [path_to_id refl] to [trefl]. *)
Definition trefl_line (a1 : tm) : tm :=
  plam (idpair (ceq (dvar 0) d1) (plam (tm_dshift (tm_dshift a1)))).

Lemma id_line_typed phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma (trefl_line a1) (TPath (ty_dshift (TId A a1 a1)) (path_to_id (plam (tm_dshift a1))) (trefl a1)).
Proof.
  intros HA Ha1.
  pose proof (wf_ty_dshift _ _ _ HA) as HAd.
  pose proof (has_ty_dshift _ _ _ _ Ha1) as Ha1d.
  pose proof (TransportTyping.refl_path_typed _ _ _ _ _ HAd Ha1d (Typing.E_refl _ _ _ _ Ha1d)) as Hrd.
  apply Typing.T_plam.
  - change (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (TId (ty_dshift A) (tm_dshift a1) (tm_dshift a1))).
    apply Typing.W_id; assumption.
  - change (has_ty (cshift_ctx phi) (dshift_ctx Gamma) (idpair (ceq (dvar 0) d1) (plam (tm_dshift (tm_dshift a1)))) (TId (ty_dshift A) (tm_dshift a1) (tm_dshift a1))).
    apply Typing.T_idpair; [apply Typing.W_id; assumption | exact Hrd |].
    apply Typing.E_refl; eapply has_ty_incl; [exact Hrd | intros ? ?; now right].
  - rewrite ty_dsubst1_shift.
    change (tm_eq phi Gamma (idpair cbot (tm_dsubst1 d0 (plam (tm_dshift (tm_dshift a1)))))
      (idpair cbot (plam (tm_dshift a1))) (TId A a1 a1)).
    rewrite tm_dsubst1_refl.
    apply Typing.E_refl, path_to_id_typed; try assumption.
    exact (TransportTyping.refl_path_typed _ _ _ _ _ HA Ha1 (Typing.E_refl _ _ _ _ Ha1)).
  - rewrite ty_dsubst1_shift.
    change (tm_eq phi Gamma (idpair (ceq d1 d1) (tm_dsubst1 d1 (plam (tm_dshift (tm_dshift a1)))))
      (idpair ctop (plam (tm_dshift a1))) (TId A a1 a1)).
    rewrite tm_dsubst1_refl.
    pose proof (TransportTyping.refl_path_typed _ _ _ _ _ HA Ha1 (Typing.E_refl _ _ _ _ Ha1)) as Hr.
    apply Typing.E_idpair.
    + apply Typing.T_idpair; [apply Typing.W_id; assumption | exact Hr |].
      apply Typing.E_refl; eapply has_ty_incl; [exact Hr | intros ? ?; now right].
    + split; apply CartesianInterval_Conj.Entailment.E_refl.
    + apply Typing.E_refl, Hr.
    + apply Typing.E_refl; eapply has_ty_incl; [exact Hr | intros ? ?; now right].
Qed.

(** * The round trip *)

Lemma path_to_id_subst tau p :
  tm_subst tau (path_to_id p) = path_to_id (tm_subst tau p).
Proof. reflexivity. Qed.

(** The motive of the round trip, over the singleton [Σ (x : A), Id A x a1]. *)
Definition round_motive (A : ty) (a1 : tm) : ty :=
  TPath (ty_dshift (TId (ty_ren S A) (fst (var 0)) (tm_ren S a1)))
    (path_to_id (id_to_path (ty_ren S A) (tm_ren S a1) (snd (var 0)))) (snd (var 0)).

Lemma round_motive_subst1 A a1 u :
  ty_subst1 u (round_motive A a1) =
  TPath (ty_dshift (TId A (fst u) a1)) (path_to_id (id_to_path A a1 (snd u))) (snd u).
Proof.
  unfold round_motive, TPath, ty_dshift, fst, snd, var, tm_ren, ty_ren, ty_subst1, Syntax.ty_subst1.
  cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite ty_subst_dshift.
  change (Syntax.ty_subst (Syntax.scons u Syntax.var) (TId (Syntax.ty_ren S A) (Syntax.fst (Syntax.var 0)) (Syntax.tm_ren S a1)))
    with (TId (ty_subst1 u (ty_ren S A)) (fst u) (tm_subst1 u (tm_ren S a1))).
  change (Syntax.tm_subst (Syntax.scons u Syntax.var) (path_to_id
          (id_to_path (Syntax.ty_ren S A) (Syntax.tm_ren S a1) (Syntax.snd (Syntax.var 0)))))
    with (tm_subst (Syntax.scons u Syntax.var) (path_to_id
          (id_to_path (ty_ren S A) (tm_ren S a1) (snd (var 0))))).
  rewrite path_to_id_subst, id_to_path_subst.
  change (ty_subst (Syntax.scons u Syntax.var) (ty_ren S A)) with (ty_subst1 u (ty_ren S A)).
  change (tm_subst (Syntax.scons u Syntax.var) (tm_ren S a1)) with (tm_subst1 u (tm_ren S a1)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

Lemma singleton_pair_parts phi Gamma A a1 u q :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> has_ty phi Gamma u A -> has_ty phi Gamma q (TId A u a1) ->
  has_ty phi Gamma (snd (pair u q)) (TId A (fst (pair u q)) a1) /\
  tm_eq phi Gamma (snd (pair u q)) q (TId A (fst (pair u q)) a1).
Proof.
  intros HA Ha1 Hu Hq; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HG.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HG HA Ha1) as HS.
  destruct (wf_sigma_inv _ _ _ _ HS) as [_ HP].
  assert (Hq' : has_ty phi Gamma q (ty_subst1 u (TId (ty_ren S A) (var 0) (tm_ren S a1))))
    by (rewrite ScontrTyping.singleton_fam_subst; exact Hq).
  pose proof (singleton_fst_beta _ _ _ _ _ _ HA Ha1 Hu Hq) as Ef.
  assert (TE : ty_eq phi Gamma (TId A u a1) (TId A (fst (pair u q)) a1))
    by (apply Typing.TE_id; [apply Typing.TE_refl, HA | apply E_sym, Ef | apply Typing.E_refl, Ha1]).
  split.
  - pose proof (Typing.T_pair _ _ _ _ _ _ HA HP Hu Hq') as Hp.
    pose proof (Typing.T_snd _ _ _ _ _ Hp) as H; rewrite ScontrTyping.singleton_fam_subst in H; exact H.
  - pose proof (Typing.E_snd_beta _ _ _ _ _ _ HA HP Hu Hq') as E.
    rewrite ScontrTyping.singleton_fam_subst in E; exact (Typing.E_conv _ _ _ _ _ _ E TE).
Qed.

(** The two sides of the round trip's type, at equal arguments. *)
Lemma round_ty_eq phi Gamma A a1 u u' q q' :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma u u' A -> tm_eq phi Gamma q q' (TId A u a1) ->
  ty_eq phi Gamma (TPath (ty_dshift (TId A u a1)) (path_to_id (id_to_path A a1 q)) q)
    (TPath (ty_dshift (TId A u' a1)) (path_to_id (id_to_path A a1 q')) q').
Proof.
  intros HA Ha1 Hu Eu Eq.
  apply Typing.TE_path; [| |]; rewrite ?ty_dsubst1_shift.
  - apply ty_eq_dshift, Typing.TE_id; [apply Typing.TE_refl, HA | exact Eu | apply Typing.E_refl, Ha1].
  - apply path_to_id_eq; [exact HA | exact Hu | exact Ha1 |].
    exact (id_to_path_eq _ _ _ _ _ _ _ HA Hu Ha1 Eq).
  - exact Eq.
Qed.

Lemma round_motive_wf phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  wf_ty phi (singleton A a1 :: Gamma) (round_motive A a1).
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
  pose proof (id_to_path_typed _ _ _ _ _ _ HA1 Hf Ha11 Hs) as Hp.
  assert (HI : wf_ty phi (singleton A a1 :: Gamma) (TId (ty_ren S A) (fst (var 0)) (tm_ren S a1)))
    by (apply Typing.W_id; assumption).
  unfold round_motive; apply Typing.W_path; [exact (wf_ty_dshift _ _ _ HI) | |]; rewrite ty_dsubst1_shift.
  - exact (path_to_id_typed _ _ _ _ _ _ HA1 Hf Ha11 Hp).
  - exact Hs.
Qed.

(** The round trip through J: [path_to_id (id_to_path q)] is joined to [q]. *)
Definition id_round (A : ty) (a1 q : tm) : tm := idJ A (round_motive A a1) (trefl_line a1) q.

Theorem id_round_typed phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma q (TId A a0 a1) ->
  has_ty phi Gamma (id_round A a1 q)
    (TPath (ty_dshift (TId A a0 a1)) (path_to_id (id_to_path A a1 q)) q).
Proof.
  intros HA Ha0 Ha1 Hq; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HG.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HG HA Ha1) as HS.
  pose proof (TransportTyping.has_ty_trefl _ _ _ _ HA Ha1) as Ht.
  assert (Hc : has_ty phi Gamma (trefl_line a1) (ty_subst1 (pair a1 (trefl a1)) (round_motive A a1))).
  { rewrite round_motive_subst1.
    destruct (singleton_pair_parts _ _ _ _ _ _ HA Ha1 Ha1 Ht) as [Hs Es].
    pose proof (singleton_fst_beta _ _ _ _ _ _ HA Ha1 Ha1 Ht) as Ef.
    apply (Typing.T_conv _ _ _ _ _ (id_line_typed _ _ _ _ HA Ha1)).
    apply (TE_trans _ _ _ (TPath (ty_dshift (TId A a1 a1)) (path_to_id (id_to_path A a1 (trefl a1))) (trefl a1))).
    - apply Typing.TE_path; rewrite ?ty_dsubst1_shift;
        [apply Typing.TE_refl, wf_ty_dshift, Typing.W_id; assumption | | apply Typing.E_refl, Ht].
      apply path_to_id_eq; [exact HA | exact Ha1 | exact Ha1 |].
      apply E_sym, id_to_path_trefl; assumption.
    - apply round_ty_eq; [exact HA | exact Ha1 | exact Ha1 | apply E_sym, Ef |].
      apply (Typing.E_conv _ _ _ _ (TId A (fst (pair a1 (trefl a1))) a1)); [apply E_sym, Es |].
      apply Typing.TE_id; [apply Typing.TE_refl, HA | exact Ef | apply Typing.E_refl, Ha1]. }
  pose proof (Typing.T_idJ _ _ _ _ _ _ _ _ Hq HA HS (round_motive_wf _ _ _ _ HA Ha1) Hc (Typing.W_id _ _ _ _ _ HA Ha0 Ha1)) as HJ.
  rewrite round_motive_subst1 in HJ.
  destruct (singleton_pair_parts _ _ _ _ _ _ HA Ha1 Ha0 Hq) as [Hs Es].
  pose proof (singleton_fst_beta _ _ _ _ _ _ HA Ha1 Ha0 Hq) as Ef.
  apply (Typing.T_conv _ _ _ _ _ HJ).
  apply round_ty_eq; [exact HA | exact Ha1 | exact (proj1 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ef)) | exact Ef | exact Es].
Qed.
