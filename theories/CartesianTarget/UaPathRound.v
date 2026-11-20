(** Part (u5b2) of docs/plans/d4-d5-cons.md, in C5: a path [p] is
    joined to [id_to_path (path_to_id p)] by a path in the path type
    ([path_round], [path_round_typed]), the converse of UaIdRound.v's
    [id_round]. By path induction: transport, along the contraction of
    the fibre of the identity over [a1] (UaFiberContr.v's [fib_contr])
    from its centre [(a1, refl)] to
    [(a0, p)], of the motive [Path (Path A x a1) (id_to_path
    (path_to_id y)) y] over the fibre's [(x, y)] ([path_round_motive]),
    from its value at the centre: [id_to_path] applied along
    UaIdRound.v's [trefl_line] ([refl_round]), with [id_to_path] at
    [trefl a1] the constant path. A function applied along a path is
    [ap] ([ap_typed]).

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1: §3.2 (pp. 6-7), a function applied along
    a path, [<i> f (p i)], and singletons contractible; §4.6 (p. 12),
    the elimination principle for paths from transport and contractible
    singletons. The paper's singleton is [(x : A) × Path A a x],
    contracted by a connection [p (i ∧ j)]; C5 has none, so the singleton
    here is the fibre of the identity, [(x : A) × Path A x a1],
    contracted by composition (UaFiberContr.v).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId UaIdRound UaFiberContr.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition TransportTyping
  IdentitySquare.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * A function applied along a path *)

Definition ap (F L : tm) : tm := plam (app (tm_dshift F) (papp (tm_dshift L) (dvar 0))).

Lemma ap_typed phi Gamma T B F L x y :
  wf_ty phi Gamma B -> has_ty phi Gamma F (TPi T (ty_ren S B)) ->
  has_ty phi Gamma L (TPath (ty_dshift T) x y) ->
  has_ty phi Gamma (ap F L) (TPath (ty_dshift B) (app F x) (app F y)).
Proof.
  intros HB HF HL.
  pose proof (has_ty_dshift _ _ _ _ HF) as HF1.
  pose proof (has_ty_papp_shift _ _ _ _ _ _ HL) as HL1.
  apply Typing.T_plam.
  - now apply wf_ty_dshift.
  - rewrite <- (ty_subst1_shift (papp (tm_dshift L) (dvar 0)) (ty_dshift B)).
    apply (T_app _ _ (ty_dshift T)); [| exact HL1].
    cbn in HF1; rewrite ty_dsubst_ren in HF1; exact HF1.
  - change (tm_eq phi Gamma (app (tm_dsubst1 d0 (tm_dshift F)) (tm_dsubst1 d0 (papp (tm_dshift L) (dvar 0))))
      (app F x) (ty_dsubst1 d0 (ty_dshift B))).
    rewrite tm_dsubst1_shift, papp_shift_end, ty_dsubst1_shift.
    rewrite <- (ty_subst1_shift (papp L d0) B).
    apply (E_app _ _ T); [apply Typing.E_refl, HF |].
    pose proof (E_papp0 _ _ _ _ _ _ HL) as E; now rewrite ty_dsubst1_shift in E.
  - change (tm_eq phi Gamma (app (tm_dsubst1 d1 (tm_dshift F)) (tm_dsubst1 d1 (papp (tm_dshift L) (dvar 0))))
      (app F y) (ty_dsubst1 d1 (ty_dshift B))).
    rewrite tm_dsubst1_shift, papp_shift_end, ty_dsubst1_shift.
    rewrite <- (ty_subst1_shift (papp L d1) B).
    apply (E_app _ _ T); [apply Typing.E_refl, HF |].
    pose proof (E_papp1 _ _ _ _ _ _ HL) as E; now rewrite ty_dsubst1_shift in E.
Qed.

(** * [id_to_path] along [trefl_line] *)

(** [id_to_path] as a function of the element of the identity type. *)
Definition path_fun (A : ty) (a1 : tm) : tm := lam (id_to_path (ty_ren S A) (tm_ren S a1) (var 0)).

Lemma path_fun_body_typed phi Gamma A a0 a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi (TId A a0 a1 :: Gamma) (id_to_path (ty_ren S A) (tm_ren S a1) (var 0))
    (ty_ren S (TPath (ty_dshift A) a0 a1)).
Proof.
  intros HA Ha0 Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HG.
  assert (HC : wf_ctx phi (TId A a0 a1 :: Gamma))
    by (apply Typing.C_cons; [exact HG | apply Typing.W_id; assumption]).
  pose proof (wf_ty_weaken _ _ _ _ HA HC) as HA1.
  assert (Hv : has_ty phi (TId A a0 a1 :: Gamma) (var 0) (TId (ty_ren S A) (tm_ren S a0) (tm_ren S a1)))
    by (change (TId (ty_ren S A) (tm_ren S a0) (tm_ren S a1)) with (ty_ren S (TId A a0 a1));
        apply Typing.T_var; [exact HC | constructor]).
  pose proof (id_to_path_typed _ _ _ _ _ _ HA1 (has_ty_weaken _ _ _ _ _ Ha0 HC)
    (has_ty_weaken _ _ _ _ _ Ha1 HC) Hv) as H.
  change (has_ty phi (TId A a0 a1 :: Gamma) (id_to_path (ty_ren S A) (tm_ren S a1) (var 0))
    (TPath (ty_ren S (ty_dshift A)) (tm_ren S a0) (tm_ren S a1))).
  unfold ty_dshift, Syntax.ty_dshift in H |- *; rewrite ty_dsubst_ren in H; exact H.
Qed.

Lemma path_fun_typed phi Gamma A a0 a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma (path_fun A a1) (TPi (TId A a0 a1) (ty_ren S (TPath (ty_dshift A) a0 a1))).
Proof.
  intros HA Ha0 Ha1; pose proof (path_fun_body_typed _ _ _ _ _ HA Ha0 Ha1) as H.
  apply T_lam; [apply Typing.W_id; assumption | exact (Presupposition.has_ty_wf_ty _ _ _ _ H) | exact H].
Qed.

Lemma path_fun_beta phi Gamma A a0 a1 q :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A -> has_ty phi Gamma q (TId A a0 a1) ->
  tm_eq phi Gamma (app (path_fun A a1) q) (id_to_path A a1 q) (TPath (ty_dshift A) a0 a1).
Proof.
  intros HA Ha0 Ha1 Hq; pose proof (path_fun_body_typed _ _ _ _ _ HA Ha0 Ha1) as H.
  pose proof (E_app_beta _ _ _ _ _ _ (Typing.W_id _ _ _ _ _ HA Ha0 Ha1) H Hq) as E.
  rewrite ty_subst1_shift in E; unfold Syntax.tm_subst1 in E.
  change (Syntax.tm_subst (Syntax.scons q Syntax.var) (id_to_path (ty_ren S A) (tm_ren S a1) (var 0)))
    with (tm_subst (Syntax.scons q Syntax.var) (id_to_path (ty_ren S A) (tm_ren S a1) (var 0))) in E.
  rewrite id_to_path_subst in E.
  change (ty_subst (Syntax.scons q Syntax.var) (ty_ren S A)) with (ty_subst1 q (ty_ren S A)) in E.
  change (tm_subst (Syntax.scons q Syntax.var) (tm_ren S a1)) with (tm_subst1 q (tm_ren S a1)) in E.
  rewrite ty_subst1_shift, tm_subst1_shift in E; exact E.
Qed.

(** The round trip at [refl]: [id_to_path] along [trefl_line]. *)
Definition refl_round (A : ty) (a1 : tm) : tm := ap (path_fun A a1) (trefl_line a1).

Lemma refl_round_typed phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma (refl_round A a1)
    (TPath (ty_dshift (TPath (ty_dshift A) a1 a1))
       (id_to_path A a1 (path_to_id (plam (tm_dshift a1)))) (plam (tm_dshift a1))).
Proof.
  intros HA Ha1.
  pose proof (TransportTyping.refl_path_typed _ _ _ _ _ HA Ha1 (Typing.E_refl _ _ _ _ Ha1)) as Hr.
  pose proof (path_to_id_typed _ _ _ _ _ _ HA Ha1 Ha1 Hr) as Hpr.
  pose proof (TransportTyping.has_ty_trefl _ _ _ _ HA Ha1) as Ht.
  assert (HP : wf_ty phi Gamma (TPath (ty_dshift A) a1 a1)) by exact (Presupposition.has_ty_wf_ty _ _ _ _ Hr).
  pose proof (ap_typed _ _ _ _ _ _ _ _ HP (path_fun_typed _ _ _ _ _ HA Ha1 Ha1) (id_line_typed _ _ _ _ HA Ha1)) as H.
  apply (Typing.T_conv _ _ _ _ _ H).
  apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HP | |].
  - exact (path_fun_beta _ _ _ _ _ _ HA Ha1 Ha1 Hpr).
  - exact (E_trans _ _ _ _ _ _ (path_fun_beta _ _ _ _ _ _ HA Ha1 Ha1 Ht) (id_to_path_trefl _ _ _ _ HA Ha1)).
Qed.

(** * The round trip *)

(** The motive of the round trip, over the fibre's [(x, y)]. *)
Definition path_round_motive (A : ty) (a1 : tm) : ty :=
  TPath (ty_dshift (TPath (ty_dshift (ty_ren S A)) (app IdentityEquiv.id_fun (fst (var 0))) (tm_ren S a1)))
    (id_to_path (ty_ren S A) (tm_ren S a1) (path_to_id (snd (var 0)))) (snd (var 0)).

Lemma path_round_motive_subst1 A a1 u :
  ty_subst1 u (path_round_motive A a1) =
  TPath (ty_dshift (TPath (ty_dshift A) (app IdentityEquiv.id_fun (fst u)) a1))
    (id_to_path A a1 (path_to_id (snd u))) (snd u).
Proof.
  unfold path_round_motive, TPath, ty_dshift, fst, snd, var, tm_ren, ty_ren, ty_subst1, Syntax.ty_subst1, app.
  cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite !ty_subst_dshift.
  cbn [Syntax.ty_subst Syntax.tm_subst Syntax.scons]. rewrite ty_subst_dshift.
  change (Syntax.tm_subst (Syntax.scons u Syntax.var) (id_to_path (Syntax.ty_ren S A) (Syntax.tm_ren S a1)
      (path_to_id (Syntax.snd (Syntax.var 0)))))
    with (tm_subst (Syntax.scons u Syntax.var) (id_to_path (ty_ren S A) (tm_ren S a1) (path_to_id (snd (var 0))))).
  rewrite id_to_path_subst, path_to_id_subst.
  change (ty_subst (Syntax.scons u Syntax.var) (ty_ren S A)) with (ty_subst1 u (ty_ren S A)).
  change (tm_subst (Syntax.scons u Syntax.var) (tm_ren S a1)) with (tm_subst1 u (tm_ren S a1)).
  change (Syntax.ty_subst (Syntax.scons u Syntax.var) (Syntax.ty_ren S A)) with (ty_subst1 u (ty_ren S A)).
  change (Syntax.tm_subst (Syntax.scons u Syntax.var) (Syntax.tm_ren S a1)) with (tm_subst1 u (tm_ren S a1)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

Lemma path_round_motive_wf phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  wf_ty phi (fib A a1 :: Gamma) (path_round_motive A a1).
Proof.
  intros HA Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HG.
  assert (HC1 : wf_ctx phi (fib A a1 :: Gamma)) by (apply Typing.C_cons; [exact HG | exact (fib_wf _ _ _ _ HA Ha1)]).
  pose proof (wf_ty_weaken _ _ _ _ HA HC1) as HA1.
  pose proof (has_ty_weaken _ _ _ _ _ Ha1 HC1) as Ha11.
  assert (Hv : has_ty phi (fib A a1 :: Gamma) (var 0) (fib (ty_ren S A) (tm_ren S a1))).
  { assert (E : ty_ren S (fib A a1) = fib (ty_ren S A) (tm_ren S a1))
      by (unfold fib; rewrite ty_ren_hfiber; reflexivity).
    rewrite <- E; apply Typing.T_var; [exact HC1 | constructor]. }
  destruct (fib_parts_typed _ _ _ _ _ Hv) as [Hf Hs].
  pose proof (T_app _ _ _ _ _ _ (IdentitySquare.id_fun_typed _ _ _ HA1) Hf) as Hi; rewrite ty_subst1_shift in Hi.
  pose proof (path_to_id_typed _ _ _ _ _ _ HA1 Hi Ha11 Hs) as Hq.
  pose proof (id_to_path_typed _ _ _ _ _ _ HA1 Hi Ha11 Hq) as Hp.
  assert (HP : wf_ty phi (fib A a1 :: Gamma)
      (TPath (ty_dshift (ty_ren S A)) (app IdentityEquiv.id_fun (fst (var 0))) (tm_ren S a1)))
    by exact (Presupposition.has_ty_wf_ty _ _ _ _ Hs).
  unfold path_round_motive; apply Typing.W_path; [exact (wf_ty_dshift _ _ _ HP) | |];
    rewrite ty_dsubst1_shift; assumption.
Qed.

Lemma path_round_motive_pair phi Gamma A a1 x q :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> has_ty phi Gamma x A ->
  has_ty phi Gamma q (TPath (ty_dshift A) x a1) ->
  ty_eq phi Gamma (ty_subst1 (pair x q) (path_round_motive A a1))
    (TPath (ty_dshift (TPath (ty_dshift A) x a1)) (id_to_path A a1 (path_to_id q)) q).
Proof.
  intros HA Ha1 Hx Hq; rewrite path_round_motive_subst1.
  pose proof (IdentitySquare.id_fun_beta _ _ _ _ HA Hx) as Hix.
  pose proof (IdentitySquare.id_fun_typed _ _ _ HA) as Hid.
  pose proof (fib_wf _ _ _ _ HA Ha1) as HF; destruct (wf_sigma_inv _ _ _ _ HF) as [_ HP].
  assert (Hq' : has_ty phi Gamma q (Syntax.ty_subst1 x (Syntax.TPath (Syntax.ty_dshift (Syntax.ty_ren S A))
    (Syntax.app (Syntax.tm_ren S IdentityEquiv.id_fun) (Syntax.var 0)) (Syntax.tm_ren S a1)))).
  { rewrite fib_fam_subst1; apply (Typing.T_conv _ _ _ _ _ Hq).
    apply Typing.TE_path; rewrite ?ty_dsubst1_shift;
      [apply Typing.TE_refl, wf_ty_dshift, HA | apply E_sym, Hix | apply Typing.E_refl, Ha1]. }
  pose proof (Typing.E_fst_beta _ _ _ _ _ _ HA HP Hx Hq') as Ef.
  pose proof (Typing.E_snd_beta _ _ _ _ _ _ HA HP Hx Hq') as Es; rewrite fib_fam_subst1 in Es.
  assert (Ea : tm_eq phi Gamma (app IdentityEquiv.id_fun (fst (pair x q))) x A).
  { pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Hid) Ef) as E1; rewrite ty_subst1_shift in E1.
    exact (E_trans _ _ _ _ _ _ E1 Hix). }
  pose proof (proj1 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ea)) as Ha.
  assert (TE : ty_eq phi Gamma (TPath (ty_dshift A) (app IdentityEquiv.id_fun (fst (pair x q))) a1)
      (TPath (ty_dshift A) x a1))
    by (apply Typing.TE_path; rewrite ?ty_dsubst1_shift;
        [apply Typing.TE_refl, wf_ty_dshift, HA | exact Ea | apply Typing.E_refl, Ha1]).
  assert (Es' : tm_eq phi Gamma (snd (pair x q)) q
      (TPath (ty_dshift A) (app IdentityEquiv.id_fun (fst (pair x q))) a1)).
  { apply (Typing.E_conv _ _ _ _ _ _ Es).
    apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HA | | apply Typing.E_refl, Ha1].
    exact (E_trans _ _ _ _ _ _ Hix (E_sym _ _ _ _ _ Ea)). }
  apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [exact (ty_eq_dshift _ _ _ _ TE) | | exact Es'].
  apply id_to_path_eq; [exact HA | exact Ha | exact Ha1 |].
  apply path_to_id_eq; [exact HA | exact Ha | exact Ha1 | exact Es'].
Qed.

(** The round trip by path induction: [id_to_path (path_to_id p)] is joined to [p]. *)
Definition path_round (A : ty) (a0 a1 p : tm) : tm :=
  transport (path_round_motive A a1) cbot (app (fib_contr A a1) (pair a0 p)) (refl_round A a1).

Theorem path_round_typed phi Gamma A a0 a1 p :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  has_ty phi Gamma (path_round A a0 a1 p)
    (TPath (ty_dshift (TPath (ty_dshift A) a0 a1)) (id_to_path A a1 (path_to_id p)) p).
Proof.
  intros HA Ha0 Ha1 Hp.
  pose proof (TransportTyping.refl_path_typed _ _ _ _ _ HA Ha1 (Typing.E_refl _ _ _ _ Ha1)) as Hr.
  assert (Hid : forall x q, has_ty phi Gamma x A -> has_ty phi Gamma q (TPath (ty_dshift A) x a1) ->
    has_ty phi Gamma q (TPath (ty_dshift A) (app IdentityEquiv.id_fun x) a1)).
  { intros x q Hx Hq; apply (Typing.T_conv _ _ _ _ _ Hq).
    apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HA | | apply Typing.E_refl, Ha1].
    apply E_sym, (IdentitySquare.id_fun_beta _ _ _ _ HA Hx). }
  pose proof (fib_pair_typed _ _ _ _ _ _ HA Ha1 Ha1 (Hid _ _ Ha1 Hr)) as Hc.
  pose proof (fib_pair_typed _ _ _ _ _ _ HA Ha1 Ha0 (Hid _ _ Ha0 Hp)) as Hy.
  pose proof (fib_path_typed _ _ _ _ _ HA Ha1 Hy) as Hl.
  assert (Hb : has_ty phi Gamma (refl_round A a1)
      (ty_subst1 (pair a1 (plam (tm_dshift a1))) (path_round_motive A a1))).
  { apply (Typing.T_conv _ _ _ _ _ (refl_round_typed _ _ _ _ HA Ha1)).
    apply TE_sym, path_round_motive_pair; assumption. }
  assert (Eq : tm_eq (cshift cbot :: cshift_ctx phi) (dshift_ctx Gamma)
      (papp (tm_dshift (app (fib_contr A a1) (pair a0 p))) (dvar 0)) (tm_dshift (pair a1 (plam (tm_dshift a1))))
      (ty_dshift (fib A a1))).
  { apply IdentitySquare.tm_eq_absurd; [apply E_hyp; now left | |].
    - apply has_ty_cof_weaken; exact (has_ty_papp_shift _ _ _ _ _ _ Hl).
    - apply has_ty_cof_weaken, has_ty_dshift, Hc. }
  pose proof (TransportTyping.has_ty_transport _ _ _ _ _ _ _ _ _
    (path_round_motive_wf _ _ _ _ HA Ha1) Hl Hc Eq Hb) as HT.
  apply (Typing.T_conv _ _ _ _ _ HT), path_round_motive_pair; assumption.
Qed.
