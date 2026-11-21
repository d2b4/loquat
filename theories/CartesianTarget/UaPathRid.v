(** Part (t5b) of docs/plans/d4-d5-cons.md, in C5, its second piece:
    paths and identity types with their ends exchanged, the form in
    which the translation of D5 reads D5's identity types. A path from
    [a0] to [a1] as an element of [Id A a1 a0] ([path_to_rid]) and back
    ([rid_to_path]), UaPathId.v's maps composed with UaIdSym.v's
    [id_sym], and their renaming and substitution; their round trips, each joined to the identity by a path
    ([rid_round_typed], [rpath_round_typed]), from UaIdRound.v's and
    UaPathRound.v's round trips and UaIdSymSym.v's [id_sym_sym],
    concatenated by UaRetract.v's [concat]; and contractibility by
    paths as contractibility by reversed identity types, D5's [isContr]
    as the translation reads it, and back ([contr_to_rid_typed],
    [contr_from_rid_typed]).

    Source: Written here, following UaPathId.v, UaIdRound.v,
    UaPathRound.v and UaEquivId.v, whose headers give the sources, with
    each identity type reversed by [id_sym].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId UaIdRound UaIdSym UaPathRound UaRetract
  UaIdSymSym UaFiberMaps.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition UaUnglueEquiv
  IdentityEquivTyping.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * The maps *)

(** A path from [a0] to [a1] as an element of [Id A a1 a0]. *)
Definition path_to_rid (A : ty) (a1 p : tm) : tm := id_sym A a1 (path_to_id p).

Lemma path_to_rid_typed phi Gamma A a0 a1 p :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  has_ty phi Gamma (path_to_rid A a1 p) (TId A a1 a0).
Proof.
  intros HA Ha0 Ha1 Hp; exact (id_sym_typed _ _ _ _ _ _ HA Ha0 Ha1 (path_to_id_typed _ _ _ _ _ _ HA Ha0 Ha1 Hp)).
Qed.

Lemma path_to_rid_eq phi Gamma A a0 a1 p p' :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma p p' (TPath (ty_dshift A) a0 a1) ->
  tm_eq phi Gamma (path_to_rid A a1 p) (path_to_rid A a1 p') (TId A a1 a0).
Proof.
  intros HA Ha0 Ha1 E; exact (id_sym_eq _ _ _ _ _ _ _ HA Ha0 Ha1 (path_to_id_eq _ _ _ _ _ _ _ HA Ha0 Ha1 E)).
Qed.

(** An element of [Id A a1 a0] as a path from [a0] to [a1]. *)
Definition rid_to_path (A : ty) (a0 a1 q : tm) : tm := id_to_path A a1 (id_sym A a0 q).

Lemma rid_to_path_typed phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma q (TId A a1 a0) ->
  has_ty phi Gamma (rid_to_path A a0 a1 q) (TPath (ty_dshift A) a0 a1).
Proof.
  intros HA Ha0 Ha1 Hq; exact (id_to_path_typed _ _ _ _ _ _ HA Ha0 Ha1 (id_sym_typed _ _ _ _ _ _ HA Ha1 Ha0 Hq)).
Qed.

Lemma rid_to_path_eq phi Gamma A a0 a1 q q' :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma q q' (TId A a1 a0) ->
  tm_eq phi Gamma (rid_to_path A a0 a1 q) (rid_to_path A a0 a1 q') (TPath (ty_dshift A) a0 a1).
Proof.
  intros HA Ha0 Ha1 E; exact (id_to_path_eq _ _ _ _ _ _ _ HA Ha0 Ha1 (id_sym_eq _ _ _ _ _ _ _ HA Ha1 Ha0 E)).
Qed.

(** At [trefl a1], the constant path. *)
Lemma rid_to_path_trefl phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma (rid_to_path A a1 a1 (trefl a1)) (plam (tm_dshift a1)) (TPath (ty_dshift A) a1 a1).
Proof.
  intros HA Ha1; eapply E_trans; [| exact (id_to_path_trefl _ _ _ _ HA Ha1)].
  apply id_to_path_eq; [exact HA | exact Ha1 | exact Ha1 | exact (id_sym_trefl _ _ _ _ HA Ha1)].
Qed.

(** * Renaming and substitution *)

Lemma path_to_rid_ren xi A a1 p :
  tm_ren xi (path_to_rid A a1 p) = path_to_rid (ty_ren xi A) (tm_ren xi a1) (tm_ren xi p).
Proof. unfold path_to_rid; now rewrite id_sym_ren. Qed.

Lemma path_to_rid_subst tau A a1 p :
  tm_subst tau (path_to_rid A a1 p) = path_to_rid (ty_subst tau A) (tm_subst tau a1) (tm_subst tau p).
Proof. unfold path_to_rid; now rewrite id_sym_subst. Qed.

Lemma rid_to_path_ren xi A a0 a1 q :
  tm_ren xi (rid_to_path A a0 a1 q) = rid_to_path (ty_ren xi A) (tm_ren xi a0) (tm_ren xi a1) (tm_ren xi q).
Proof. unfold rid_to_path; now rewrite id_to_path_ren, id_sym_ren. Qed.

Lemma rid_to_path_subst tau A a0 a1 q :
  tm_subst tau (rid_to_path A a0 a1 q) = rid_to_path (ty_subst tau A) (tm_subst tau a0) (tm_subst tau a1) (tm_subst tau q).
Proof. unfold rid_to_path; now rewrite id_to_path_subst, id_sym_subst. Qed.

(** * The round trips *)

(** [path_to_rid (rid_to_path q)] is joined to [q]: UaIdRound.v's
    [id_round] at [id_sym q], reversed pointwise, then [id_sym] after
    itself. *)
Definition rid_round (A : ty) (a0 a1 q : tm) : tm :=
  concat (TId A a1 a0) (path_to_rid A a1 (rid_to_path A a0 a1 q))
    (id_sym_path A a1 (id_round A a1 (id_sym A a0 q))) (id_sym_sym A a0 q).

Theorem rid_round_typed phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma q (TId A a1 a0) ->
  has_ty phi Gamma (rid_round A a0 a1 q)
    (TPath (ty_dshift (TId A a1 a0)) (path_to_rid A a1 (rid_to_path A a0 a1 q)) q).
Proof.
  intros HA Ha0 Ha1 Hq.
  pose proof (id_sym_typed _ _ _ _ _ _ HA Ha1 Ha0 Hq) as HQ.
  pose proof (id_to_path_typed _ _ _ _ _ _ HA Ha0 Ha1 HQ) as HP.
  pose proof (path_to_id_typed _ _ _ _ _ _ HA Ha0 Ha1 HP) as HQ'.
  pose proof (id_round_typed _ _ _ _ _ _ HA Ha0 Ha1 HQ) as HR.
  pose proof (id_sym_path_typed _ _ _ _ _ _ _ _ HA Ha0 Ha1 HQ' HQ HR) as H1.
  pose proof (id_sym_sym_typed _ _ _ _ _ _ HA Ha1 Ha0 Hq) as H2.
  unfold rid_round; apply (concat_typed _ _ _ _ (id_sym A a1 (id_sym A a0 q)));
    [apply Typing.W_id; assumption | | | exact H1 | exact H2].
  - exact (id_sym_typed _ _ _ _ _ _ HA Ha0 Ha1 HQ').
  - exact (id_sym_typed _ _ _ _ _ _ HA Ha0 Ha1 HQ).
Qed.

(** [rid_to_path (path_to_rid p)] is joined to [p]: [id_to_path] along
    [id_sym] after itself, then UaPathRound.v's [path_round]. *)
Definition rpath_round (A : ty) (a0 a1 p : tm) : tm :=
  concat (TPath (ty_dshift A) a0 a1) (rid_to_path A a0 a1 (path_to_rid A a1 p))
    (ap (path_fun A a1) (id_sym_sym A a1 (path_to_id p))) (path_round A a0 a1 p).

Theorem rpath_round_typed phi Gamma A a0 a1 p :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  has_ty phi Gamma (rpath_round A a0 a1 p)
    (TPath (ty_dshift (TPath (ty_dshift A) a0 a1)) (rid_to_path A a0 a1 (path_to_rid A a1 p)) p).
Proof.
  intros HA Ha0 Ha1 Hp.
  pose proof (path_to_id_typed _ _ _ _ _ _ HA Ha0 Ha1 Hp) as HP.
  pose proof (id_sym_typed _ _ _ _ _ _ HA Ha0 Ha1 HP) as H1.
  pose proof (id_sym_typed _ _ _ _ _ _ HA Ha1 Ha0 H1) as H2.
  assert (HT : wf_ty phi Gamma (TPath (ty_dshift A) a0 a1)) by exact (Presupposition.has_ty_wf_ty _ _ _ _ Hp).
  pose proof (ap_typed _ _ _ _ _ _ _ _ HT (path_fun_typed _ _ _ _ _ HA Ha0 Ha1)
    (id_sym_sym_typed _ _ _ _ _ _ HA Ha0 Ha1 HP)) as HL.
  assert (HL' : has_ty phi Gamma (ap (path_fun A a1) (id_sym_sym A a1 (path_to_id p)))
      (TPath (ty_dshift (TPath (ty_dshift A) a0 a1))
        (id_to_path A a1 (id_sym A a0 (id_sym A a1 (path_to_id p)))) (id_to_path A a1 (path_to_id p)))).
  { apply (Typing.T_conv _ _ _ _ _ HL).
    apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HT | |].
    - exact (path_fun_beta _ _ _ _ _ _ HA Ha0 Ha1 H2).
    - exact (path_fun_beta _ _ _ _ _ _ HA Ha0 Ha1 HP). }
  unfold rpath_round; apply (concat_typed _ _ _ _ (id_to_path A a1 (path_to_id p)));
    [exact HT | | | exact HL' | exact (path_round_typed _ _ _ _ _ _ HA Ha0 Ha1 Hp)].
  - exact (id_to_path_typed _ _ _ _ _ _ HA Ha0 Ha1 H2).
  - exact (id_to_path_typed _ _ _ _ _ _ HA Ha0 Ha1 HP).
Qed.

(** * Contractibility by reversed identity types *)

(** D5's [isContr T] as the translation reads it, the ends of its
    identity type exchanged: [Σ (x : T), Π (y : T), Id T y x]. *)
Definition rcontr_id (T : ty) : ty :=
  TSigma T (TPi (ty_ren S T) (TId (ty_ren S (ty_ren S T)) (var 0) (var 1))).

Lemma rcontr_id_snd_ty T x :
  ty_subst1 x (TPi (ty_ren S T) (TId (ty_ren S (ty_ren S T)) (var 0) (var 1)))
  = TPi T (TId (ty_ren S T) (var 0) (tm_ren S x)).
Proof.
  rewrite ty_subst1_pi_shift; unfold ty_ren, tm_ren, var, ty_subst.
  cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite ty_subst_up_shift.
  change (Syntax.ty_subst (Syntax.scons x Syntax.var) (Syntax.ty_ren S T)) with (ty_subst1 x (ty_ren S T)).
  rewrite ty_subst1_shift; reflexivity.
Qed.

Lemma rcontr_id_wf phi Gamma T : wf_ty phi Gamma T -> wf_ty phi Gamma (rcontr_id T).
Proof.
  intros HT; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1.
  assert (HC2 : wf_ctx phi (ty_ren S T :: T :: Gamma)) by (apply Typing.C_cons; [exact HC1 | exact HT1]).
  apply Typing.W_sigma; [exact HT |]; apply Typing.W_pi; [exact HT1 |].
  apply Typing.W_id; [exact (wf_ty_weaken _ _ _ _ HT1 HC2) | |]; apply Typing.T_var; try exact HC2; repeat constructor.
Qed.

(** A proof [c] of contractibility by paths gives one by reversed
    identity types: the centre [fst c], and at [y] the path [snd c y]
    as an element of [Id T y (fst c)]. *)
Definition contr_to_rid (T : ty) (c : tm) : tm :=
  pair (fst c) (lam (path_to_rid (ty_ren S T) (var 0) (app (tm_ren S (snd c)) (var 0)))).

Theorem contr_to_rid_typed phi Gamma T c :
  wf_ty phi Gamma T -> has_ty phi Gamma c (contractible T) -> has_ty phi Gamma (contr_to_rid T c) (rcontr_id T).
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
  pose proof (rcontr_id_wf _ _ _ HT) as HW; unfold rcontr_id in HW |- *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP].
  unfold contr_to_rid; apply Typing.T_pair; [exact HT | exact HP | exact Hf |].
  rewrite rcontr_id_snd_ty.
  pose proof (path_to_rid_typed _ _ _ _ _ _ HT1 (has_ty_weaken _ _ _ _ _ Hf HC1) Hv Ha) as Hb.
  apply Typing.T_lam; [exact HT | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hb) | exact Hb].
Qed.

(** And back: at [y], [snd c y] as a path from [fst c] to [y]. *)
Definition contr_from_rid (T : ty) (c : tm) : tm :=
  pair (fst c) (lam (rid_to_path (ty_ren S T) (tm_ren S (fst c)) (var 0) (app (tm_ren S (snd c)) (var 0)))).

Theorem contr_from_rid_typed phi Gamma T c :
  wf_ty phi Gamma T -> has_ty phi Gamma c (rcontr_id T) -> has_ty phi Gamma (contr_from_rid T c) (contractible T).
Proof.
  intros HT Hc; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  unfold rcontr_id in Hc.
  pose proof (Typing.T_fst _ _ _ _ _ Hc) as Hf.
  pose proof (Typing.T_snd _ _ _ _ _ Hc) as Hs; rewrite rcontr_id_snd_ty in Hs.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1.
  pose proof (has_ty_weaken _ _ _ _ _ Hs HC1) as Hs1.
  assert (Hv : has_ty phi (T :: Gamma) (var 0) (ty_ren S T)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (Typing.T_app _ _ (ty_ren S T)
    (ty_ren (up_ren S) (TId (ty_ren S T) (var 0) (tm_ren S (fst c)))) _ _ Hs1 Hv) as Ha.
  rewrite ty_subst1_var0_shift in Ha.
  pose proof (rid_to_path_typed _ _ _ _ _ _ HT1 (has_ty_weaken _ _ _ _ _ Hf HC1) Hv Ha) as Hp.
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HT) as HW; try rewrite contractible_def in HW |- *;
    unfold contractible in HW |- *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP].
  unfold contr_from_rid; apply Typing.T_pair; [exact HT | exact HP | exact Hf |].
  rewrite <- UaUnglueEquiv.contr_snd_ty.
  apply Typing.T_lam; [exact HT | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hp) | exact Hp].
Qed.
