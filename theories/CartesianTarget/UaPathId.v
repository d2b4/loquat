(** Part (u5a) of docs/plans/d4-d5-cons.md, in C5: from paths to Swan
    identity types and back. A path [p] as the element [idpair ⊥ p] of the identity type
    ([path_to_id], [path_to_id_typed]); an element [q] of an identity
    type as a path, by J at the motive [Path (fst x) a1] over the
    singleton ([id_to_path], [id_to_path_typed]); and a proof of
    contractibility by paths as one by identity types, D5's [isContr]
    translated ([contr_to_id], [contr_to_id_typed]).

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §9.1 (p. 24): the identity type's
    elements [(ω, φ)], a path marked constant where [φ] holds, and its
    remark that a type is contractible by paths if, and only if, it is
    by identity types. Difference: C5's J, as its Typing.v takes it
    from Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, MSCS 31, 2021,
    published version, §2.16, has its motive over the singleton type
    [Σ x, Id x a1], so the motive here is [Path (fst x) a1].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition TransportTyping ElimEqTyping
  UaUnglueEquiv.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; simpl in *; tauto.

(** * Paths as elements of identity types *)

Definition path_to_id (p : tm) : tm := idpair cbot p.

Lemma path_to_id_typed phi Gamma A a0 a1 p :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  has_ty phi Gamma (path_to_id p) (TId A a0 a1).
Proof.
  intros HA Ha0 Ha1 Hp.
  assert (Hb : entails (cbot :: phi) cbot) by (apply E_hyp; now left).
  assert (HA' : wf_ty (cbot :: phi) Gamma A) by (eapply wf_ty_incl; [exact HA | inc_cof]).
  assert (Ha0' : has_ty (cbot :: phi) Gamma a0 A) by (eapply has_ty_incl; [exact Ha0 | inc_cof]).
  assert (Ha1' : has_ty (cbot :: phi) Gamma a1 A) by (eapply has_ty_incl; [exact Ha1 | inc_cof]).
  assert (Hp' : has_ty (cbot :: phi) Gamma p (TPath (ty_dshift A) a0 a1)) by (eapply has_ty_incl; [exact Hp | inc_cof]).
  assert (Hr : has_ty (cbot :: phi) Gamma (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1)).
  { apply TransportTyping.refl_path_typed; [exact HA' | exact Ha0' |].
    apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; assumption. }
  apply Typing.T_idpair; [apply Typing.W_id; assumption | exact Hp |].
  apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; assumption.
Qed.

(** * Elements of identity types as paths *)

(** J's motive over the singleton [Σ (x : A), Id A x a1]: [Path A (fst x) a1]. *)
Definition path_motive (A : ty) (a1 : tm) : ty :=
  TPath (ty_dshift (ty_ren S A)) (fst (var 0)) (tm_ren S a1).

Lemma path_motive_subst1 A a1 u :
  ty_subst1 u (path_motive A a1) = TPath (ty_dshift A) (fst u) a1.
Proof.
  unfold path_motive, TPath, ty_dshift, ty_ren, tm_ren, var, fst, ty_subst1, ty_subst.
  cbn [Syntax.ty_subst Syntax.tm_subst].
  unfold Syntax.ty_subst1; cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite ty_subst_dshift.
  change (Syntax.ty_subst (Syntax.scons u Syntax.var) (Syntax.ty_ren S A)) with (ty_subst1 u (ty_ren S A)).
  change (Syntax.tm_subst (Syntax.scons u Syntax.var) (Syntax.tm_ren S a1)) with (tm_subst1 u (tm_ren S a1)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

(** The singleton's second component at [x := u]: [Id A u a1]. *)
Lemma singleton_snd_subst1 A a1 u :
  ty_subst1 u (TId (ty_ren S A) (var 0) (tm_ren S a1)) = TId A u a1.
Proof.
  unfold ty_ren, tm_ren, var, ty_subst1, Syntax.ty_subst1; cbn [Syntax.ty_subst Syntax.tm_subst].
  change (Syntax.ty_subst (Syntax.scons u Syntax.var) (Syntax.ty_ren S A)) with (ty_subst1 u (ty_ren S A)).
  change (Syntax.tm_subst (Syntax.scons u Syntax.var) (Syntax.tm_ren S a1)) with (tm_subst1 u (tm_ren S a1)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

(** [fst (a, q)] is [a] in the singleton. *)
Lemma singleton_fst_beta phi Gamma A a1 u q :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> has_ty phi Gamma u A -> has_ty phi Gamma q (TId A u a1) ->
  tm_eq phi Gamma (fst (pair u q)) u A.
Proof.
  intros HA Ha1 Hu Hq; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  destruct (wf_sigma_inv _ _ _ _ HS) as [_ HP].
  apply (Typing.E_fst_beta _ _ _ _ _ _ HA HP Hu); rewrite singleton_snd_subst1; exact Hq.
Qed.

Lemma path_motive_wf phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  wf_ty phi (singleton A a1 :: Gamma) (path_motive A a1).
Proof.
  intros HA Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  assert (HC1 : wf_ctx phi (singleton A a1 :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HS]).
  assert (HA1 : wf_ty phi (singleton A a1 :: Gamma) (ty_ren S A)) by exact (wf_ty_weaken _ _ _ _ HA HC1).
  apply Typing.W_path; [exact (wf_ty_dshift _ _ _ HA1) | |]; rewrite ty_dsubst1_shift.
  - assert (Hv : has_ty phi (singleton A a1 :: Gamma) (var 0) (ty_ren S (singleton A a1)))
      by (apply Typing.T_var; [exact HC1 | constructor]).
    exact (Typing.T_fst _ _ _ _ _ Hv).
  - exact (has_ty_weaken _ _ _ _ _ Ha1 HC1).
Qed.

(** The motive at [(a1, trefl a1)] is [Path A a1 a1]. *)
Lemma path_motive_refl_eq phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  ty_eq phi Gamma (TPath (ty_dshift A) a1 a1) (ty_subst1 (pair a1 (trefl a1)) (path_motive A a1)).
Proof.
  intros HA Ha1; rewrite path_motive_subst1.
  apply Typing.TE_path; [apply Typing.TE_refl, (wf_ty_dshift _ _ _ HA) | |]; rewrite ty_dsubst1_shift;
    [| apply Typing.E_refl, Ha1].
  apply E_sym, (singleton_fst_beta _ _ _ a1); [exact HA | exact Ha1 | exact Ha1 |].
  exact (TransportTyping.has_ty_trefl _ _ _ _ HA Ha1).
Qed.

Lemma path_motive_subst_up tau A a1 :
  ty_subst (up tau) (path_motive A a1) = path_motive (ty_subst tau A) (tm_subst tau a1).
Proof.
  unfold path_motive, TPath, ty_dshift, ty_ren, tm_ren, var, fst, ty_subst, tm_subst.
  cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite ty_subst_dshift.
  change (Syntax.ty_subst (up tau) (Syntax.ty_ren S A)) with (ty_subst (up tau) (ty_ren S A)).
  change (Syntax.tm_subst (up tau) (Syntax.tm_ren S a1)) with (tm_subst (up tau) (tm_ren S a1)).
  rewrite ty_subst_up_shift, tm_subst_up_shift; reflexivity.
Qed.

Definition id_to_path (A : ty) (a1 q : tm) : tm := idJ A (path_motive A a1) (plam (tm_dshift a1)) q.

Lemma id_to_path_subst tau A a1 q :
  tm_subst tau (id_to_path A a1 q) = id_to_path (ty_subst tau A) (tm_subst tau a1) (tm_subst tau q).
Proof.
  unfold id_to_path, tm_subst at 1; cbn [Syntax.tm_subst].
  rewrite path_motive_subst_up.
  unfold plam, tm_dshift; cbn [Syntax.tm_subst]. rewrite tm_subst_dshift; reflexivity.
Qed.

(** J's base, the constant path at [a1], at the motive's type there. *)
Lemma path_motive_base_typed phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma (plam (tm_dshift a1)) (ty_subst1 (pair a1 (trefl a1)) (path_motive A a1)).
Proof.
  intros HA Ha1; apply (Typing.T_conv _ _ _ (TPath (ty_dshift A) a1 a1)); [| exact (path_motive_refl_eq _ _ _ _ HA Ha1)].
  exact (TransportTyping.refl_path_typed _ _ _ _ _ HA Ha1 (Typing.E_refl _ _ _ _ Ha1)).
Qed.

(** The motive at [(a0, q)] is [Path A a0 a1]. *)
Lemma path_motive_pair_eq phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A -> has_ty phi Gamma q (TId A a0 a1) ->
  ty_eq phi Gamma (ty_subst1 (pair a0 q) (path_motive A a1)) (TPath (ty_dshift A) a0 a1).
Proof.
  intros HA Ha0 Ha1 Hq; rewrite path_motive_subst1.
  apply Typing.TE_path; [apply Typing.TE_refl, (wf_ty_dshift _ _ _ HA) | |]; rewrite ty_dsubst1_shift;
    [| apply Typing.E_refl, Ha1].
  exact (singleton_fst_beta _ _ _ a1 _ _ HA Ha1 Ha0 Hq).
Qed.

Lemma id_to_path_typed phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma q (TId A a0 a1) ->
  has_ty phi Gamma (id_to_path A a1 q) (TPath (ty_dshift A) a0 a1).
Proof.
  intros HA Ha0 Ha1 Hq.
  pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha0) as HC.
  pose proof (ElimEqTyping.wf_ty_singleton _ _ _ _ HC HA Ha1) as HS.
  apply (Typing.T_conv _ _ _ (ty_subst1 (pair a0 q) (path_motive A a1))); [| exact (path_motive_pair_eq _ _ _ _ _ _ HA Ha0 Ha1 Hq)].
  apply (Typing.T_idJ _ _ _ _ a1); [exact Hq | exact HA | exact HS | exact (path_motive_wf _ _ _ _ HA Ha1) | | apply Typing.W_id; assumption].
  exact (path_motive_base_typed _ _ _ _ HA Ha1).
Qed.

(** * Contractibility by identity types *)

(** D5's [isContr T] translated: [Σ (x : T), Π (y : T), Id T x y]. *)
Definition contr_id (T : ty) : ty :=
  TSigma T (TPi (ty_ren S T) (TId (ty_ren S (ty_ren S T)) (var 1) (var 0))).

Lemma contr_id_snd_ty T x :
  ty_subst1 x (TPi (ty_ren S T) (TId (ty_ren S (ty_ren S T)) (var 1) (var 0)))
  = TPi T (TId (ty_ren S T) (tm_ren S x) (var 0)).
Proof.
  rewrite ty_subst1_pi_shift; unfold ty_ren, tm_ren, var, ty_subst.
  cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite ty_subst_up_shift.
  change (Syntax.ty_subst (Syntax.scons x Syntax.var) (Syntax.ty_ren S T)) with (ty_subst1 x (ty_ren S T)).
  rewrite ty_subst1_shift; reflexivity.
Qed.

Lemma contr_id_wf phi Gamma T : wf_ty phi Gamma T -> wf_ty phi Gamma (contr_id T).
Proof.
  intros HT; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1.
  assert (HC2 : wf_ctx phi (ty_ren S T :: T :: Gamma)) by (apply Typing.C_cons; [exact HC1 | exact HT1]).
  apply Typing.W_sigma; [exact HT |]; apply Typing.W_pi; [exact HT1 |].
  apply Typing.W_id; [exact (wf_ty_weaken _ _ _ _ HT1 HC2) | |]; apply Typing.T_var; try exact HC2; repeat constructor.
Qed.

(** A proof [c] of contractibility by paths gives one by identity
    types: the centre [fst c], and at [y] the path [snd c y] as an
    element of the identity type. *)
Definition contr_to_id (c : tm) : tm :=
  pair (fst c) (lam (path_to_id (app (tm_ren S (snd c)) (var 0)))).

Theorem contr_to_id_typed phi Gamma T c :
  wf_ty phi Gamma T -> has_ty phi Gamma c (contractible T) -> has_ty phi Gamma (contr_to_id c) (contr_id T).
Proof.
  intros HT Hc; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  try rewrite contractible_def in Hc; unfold contractible in Hc.
  pose proof (Typing.T_fst _ _ _ _ _ Hc) as Hf.
  pose proof (Typing.T_snd _ _ _ _ _ Hc) as Hs; rewrite <- UaUnglueEquiv.contr_snd_ty in Hs.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1.
  pose proof (has_ty_weaken _ _ _ _ _ Hs HC1) as Hs1.
  assert (Hv : has_ty phi (T :: Gamma) (var 0) (ty_ren S T)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (Typing.T_app _ _ (ty_ren S T)
    (ty_ren (up_ren S) (TPath (ty_dshift (ty_ren S T)) (tm_ren S (fst c)) (var 0))) _ _ Hs1 Hv) as Ha.
  rewrite ty_subst1_var0_shift in Ha.
  pose proof (contr_id_wf _ _ _ HT) as HW; unfold contr_id in HW |- *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP].
  unfold contr_to_id; apply Typing.T_pair; [exact HT | exact HP | exact Hf |].
  rewrite contr_id_snd_ty.
  assert (Hb : has_ty phi (T :: Gamma) (path_to_id (app (tm_ren S (snd c)) (var 0)))
    (TId (ty_ren S T) (tm_ren S (fst c)) (var 0))).
  { apply path_to_id_typed; [exact HT1 | exact (has_ty_weaken _ _ _ _ _ Hf HC1) | exact Hv | exact Ha]. }
  apply Typing.T_lam; [exact HT | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hb) | exact Hb].
Qed.
