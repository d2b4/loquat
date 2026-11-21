(** Part (t5c) of docs/plans/d4-d5-cons.md, in C5, its last piece: a
    proof of contractibility by reversed identity types extends a
    partial one, given a proof by paths. At [Σ], D5's [isContr] as the
    translation reads it, the ends of its identity type exchanged
    ([rcontr_id_ext], [rcontr_id_ext_typed]), pointwise
    ([pi_rcontr_id_ext], [pi_rcontr_id_ext_typed]), and at D5's
    [isEquiv f] as the translation reads it, given C5's [is_equiv f]
    ([is_equiv_rid_ext], [is_equiv_rid_ext_typed]). The extension in
    one identity type is UaIdExt.v's [id_ext] at the exchanged ends.

    Source: Written here, following UaIdExt.v, whose header gives the
    source, with each identity type reversed; the fibres by reversed
    identity types are contractible by paths by UaEquivRid.v's
    [fib_contr_rpaths].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaRetract UaPathRid UaFiberRid UaEquivRid
  UaIdExt.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition Renaming ContextLaws
  ComGlueLaws IdentityEquiv.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** At [Σ]: contractibility by reversed identity types, extended. *)
Definition rcontr_id_ext (A : ty) (c : tm) (a : cof) (u : tm) : tm :=
  pair (contr_extend A c a (fst u))
    (lam (id_ext (ty_ren S A) (tm_ren S c) a (var 0) (app (tm_ren S (snd u)) (var 0))
      (tm_ren S (contr_extend A c a (fst u))))).

Lemma rcontr_id_ext_typed phi Gamma A c a u :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) ->
  has_ty (a :: phi) Gamma u (rcontr_id A) ->
  has_ty phi Gamma (rcontr_id_ext A c a u) (rcontr_id A) /\
  tm_eq (a :: phi) Gamma (rcontr_id_ext A c a u) u (rcontr_id A).
Proof.
  intros HA Hc Hu.
  pose proof (rcontr_id_wf _ _ _ HA) as HCA; unfold rcontr_id in HCA, Hu.
  destruct (wf_sigma_inv _ _ _ _ HCA) as [_ HP].
  pose proof (Typing.T_fst _ _ _ _ _ Hu) as Hfu.
  pose proof (Typing.T_snd _ _ _ _ _ Hu) as Hs; rewrite rcontr_id_snd_ty in Hs.
  destruct (has_ty_contr_extend _ _ _ _ _ _ HA Hc Hfu) as [Hx Ex].
  set (x := contr_extend A c a (fst u)) in *.
  assert (HC1 : wf_ctx phi (A :: Gamma)) by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA]).
  assert (HC1a : wf_ctx (a :: phi) (A :: Gamma)) by exact (Renaming.wf_ctx_cof_weaken _ _ _ HC1).
  pose proof (wf_ty_weaken _ _ _ _ HA HC1) as HA1.
  pose proof (has_ty_weaken _ _ _ _ _ Hc HC1) as Hc1; rewrite ComGlueLaws.ty_ren_contractible in Hc1.
  pose proof (has_ty_weaken _ _ _ _ _ Hx HC1) as Hx1.
  assert (Hy1 : has_ty phi (A :: Gamma) (var 0) (ty_ren S A)) by (apply Typing.T_var; [exact HC1 | constructor]).
  assert (Hy1a : has_ty (a :: phi) (A :: Gamma) (var 0) (ty_ren S A)) by (apply Typing.T_var; [exact HC1a | constructor]).
  pose proof (has_ty_weaken _ _ _ _ _ Hs HC1a) as Hs1.
  pose proof (Typing.T_app _ _ (ty_ren S A)
    (ty_ren (Renamings.up_ren S) (TId (ty_ren S A) (var 0) (tm_ren S (fst u)))) _ _ Hs1 Hy1a) as Hq0.
  rewrite ty_subst1_var0_shift in Hq0.
  pose proof (Renaming.tm_eq_ren _ _ _ S _ _ _ (ContextLaws.ren_ok_shift _ _) HC1a Ex) as Ex1.
  assert (EP : ty_eq (a :: phi) (A :: Gamma) (TId (ty_ren S A) (var 0) (tm_ren S (fst u)))
    (TId (ty_ren S A) (var 0) (tm_ren S x))).
  { apply Typing.TE_id; [apply Typing.TE_refl; eapply wf_ty_incl; [exact HA1 | inc_cof] |
      apply Typing.E_refl, Hy1a | apply E_sym, Ex1]. }
  pose proof (Typing.T_conv _ _ _ _ _ Hq0 EP) as Hq.
  destruct (id_ext_typed _ _ _ _ _ _ _ _ HA1 Hc1 Hy1 Hx1 Hq) as [HL EL].
  set (L := id_ext _ _ _ _ _ _) in *.
  assert (Hl : has_ty phi Gamma (lam L) (TPi A (TId (ty_ren S A) (var 0) (tm_ren S x)))).
  { apply Typing.T_lam; [exact HA | exact (Presupposition.has_ty_wf_ty _ _ _ _ HL) | exact HL]. }
  split.
  - unfold rcontr_id_ext, rcontr_id; fold x.
    apply Typing.T_pair; [exact HA | exact HP | exact Hx |].
    rewrite rcontr_id_snd_ty; exact Hl.
  - assert (HAa : wf_ty (a :: phi) Gamma A) by (eapply wf_ty_incl; [exact HA | inc_cof]).
    assert (HPa : wf_ty (a :: phi) (A :: Gamma) (TPi (ty_ren S A) (TId (ty_ren S (ty_ren S A)) (var 0) (var 1))))
      by (eapply wf_ty_incl; [exact HP | inc_cof]).
    unfold rcontr_id_ext, rcontr_id; fold x.
    apply (E_trans _ _ _ (pair (fst u) (snd u))); [| apply E_sym, Typing.E_pair_eta; exact Hu].
    apply Typing.E_pair; [exact HAa | exact HPa | exact Ex |].
    rewrite rcontr_id_snd_ty.
    assert (Hs' : has_ty (a :: phi) Gamma (snd u) (TPi A (TId (ty_ren S A) (var 0) (tm_ren S x)))).
    { apply (Typing.T_conv _ _ _ _ _ Hs), Typing.TE_pi; [exact HAa | apply Typing.TE_refl, HAa | exact EP]. }
    apply (E_trans _ _ _ (lam (app (tm_ren S (snd u)) (var 0)))); [| apply E_sym, Typing.E_lam_eta, Hs'].
    apply Typing.E_lam; [exact HAa | exact EL].
Qed.

(** Pointwise, at a family over [B] contractible by paths. *)
Definition pi_rcontr_id_ext (X : ty) (p : tm) (a : cof) (w : tm) : tm :=
  lam (rcontr_id_ext X (app (tm_ren S p) (var 0)) a (app (tm_ren S w) (var 0))).

Lemma pi_rcontr_id_ext_typed phi Gamma B X p a w :
  wf_ty phi (B :: Gamma) X -> has_ty phi Gamma p (TPi B (contractible X)) ->
  has_ty (a :: phi) Gamma w (TPi B (rcontr_id X)) ->
  has_ty phi Gamma (pi_rcontr_id_ext X p a w) (TPi B (rcontr_id X)) /\
  tm_eq (a :: phi) Gamma (pi_rcontr_id_ext X p a w) w (TPi B (rcontr_id X)).
Proof.
  intros HX Hp Hw.
  pose proof (wf_ty_wf_ctx _ _ _ HX) as HC1.
  assert (HB : wf_ty phi Gamma B) by (inversion HC1; assumption).
  assert (HC1a : wf_ctx (a :: phi) (B :: Gamma)) by exact (Renaming.wf_ctx_cof_weaken _ _ _ HC1).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  assert (Hva : has_ty (a :: phi) (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1a | constructor]).
  assert (Hp1 : has_ty phi (B :: Gamma) (app (tm_ren S p) (var 0)) (contractible X)).
  { rewrite <- (ty_subst1_var0_shift (contractible X)).
    apply (Typing.T_app _ _ (ty_ren S B)); [exact (has_ty_weaken _ _ _ _ _ Hp HC1) | exact Hv]. }
  assert (Hw1 : has_ty (a :: phi) (B :: Gamma) (app (tm_ren S w) (var 0)) (rcontr_id X)).
  { rewrite <- (ty_subst1_var0_shift (rcontr_id X)).
    apply (Typing.T_app _ _ (ty_ren S B)); [exact (has_ty_weaken _ _ _ _ _ Hw HC1a) | exact Hva]. }
  destruct (rcontr_id_ext_typed _ _ _ _ _ _ HX Hp1 Hw1) as [H E].
  pose proof (rcontr_id_wf _ _ _ HX) as HCX.
  split.
  - apply Typing.T_lam; [exact HB | exact HCX | exact H].
  - assert (HBa : wf_ty (a :: phi) Gamma B) by (eapply wf_ty_incl; [exact HB | inc_cof]).
    apply (E_trans _ _ _ (lam (app (tm_ren S w) (var 0)))); [| apply E_sym, Typing.E_lam_eta, Hw].
    apply Typing.E_lam; [exact HBa | exact E].
Qed.

(** C5's [is_equiv f] as the fibres by reversed identity types
    contractible by paths, fibre by fibre. *)
Definition is_equiv_paths_rid (T B : ty) (f p : tm) : tm :=
  lam (fib_contr_rpaths (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0) (app (tm_ren S p) (var 0))).

Lemma is_equiv_paths_rid_typed phi Gamma T B f p :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma p (IdentityEquiv.is_equiv T B f) ->
  has_ty phi Gamma (is_equiv_paths_rid T B f p)
    (TPi B (contractible (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)))) /\
  wf_ty phi (B :: Gamma) (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)).
Proof.
  intros HT HB Hf Hp; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HB]).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1; pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  unfold IdentityEquiv.is_equiv in Hp.
  pose proof (has_ty_weaken _ _ _ _ _ Hp HC1) as Hp1.
  pose proof (Typing.T_app _ _ (ty_ren S B) (ty_ren (Renamings.up_ren S)
    (contractible (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)))) _ _ Hp1 Hv) as Ha.
  rewrite ty_subst1_var0_shift in Ha.
  pose proof (fib_contr_rpaths_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hv Ha) as Hb.
  split; [| exact (hfiber_rid_wf _ _ _ _ _ _ HT1 HB1 Hf1 Hv)].
  apply Typing.T_lam; [exact HB | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hb) | exact Hb].
Qed.

(** At D5's [isEquiv] as the translation reads it: a partial proof
    extended, given C5's [is_equiv f]. *)
Definition is_equiv_rid_ext (T B : ty) (f p : tm) (a : cof) (w : tm) : tm :=
  pi_rcontr_id_ext (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)) (is_equiv_paths_rid T B f p) a w.

Theorem is_equiv_rid_ext_typed phi Gamma T B f p a w :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma p (IdentityEquiv.is_equiv T B f) -> has_ty (a :: phi) Gamma w (is_equiv_rid T B f) ->
  has_ty phi Gamma (is_equiv_rid_ext T B f p a w) (is_equiv_rid T B f) /\
  tm_eq (a :: phi) Gamma (is_equiv_rid_ext T B f p a w) w (is_equiv_rid T B f).
Proof.
  intros HT HB Hf Hp Hw.
  destruct (is_equiv_paths_rid_typed _ _ _ _ _ _ HT HB Hf Hp) as [Hq HX].
  unfold is_equiv_rid in Hw |- *.
  exact (pi_rcontr_id_ext_typed _ _ _ _ _ _ _ HX Hq Hw).
Qed.
