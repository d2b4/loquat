(** Part (u5b4) of docs/plans/d4-d5-cons.md, in C5: a proof of
    contractibility by identity types extends a partial one, given a
    proof by paths. In [Id A x y]: from [q] on a cofibration [a], the
    element [path_to_id] of [contr_line]'s path, which is
    [id_to_path q] where [a] holds, composed along [id_round q], so
    that it is [q] where [a] holds ([id_ext], [id_ext_typed]). Then at
    [Σ], D5's [isContr] with its ends kept ([contr_id_ext],
    [contr_id_ext_typed]), pointwise ([pi_contr_id_ext]), and at
    D5's [isEquiv f] with its ends kept, given C5's [is_equiv f]
    ([is_equiv_id_ext], [is_equiv_id_ext_typed]), as UaContrProp.v
    does by paths.
    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §5.1 (p. 12), the operation
    [contr p [φ ↦ u]] that UaContrProp.v follows, and §9.1 (p. 24), the
    identity types and the path types of a type equivalent. Difference:
    the partial element of the identity type is reached by a composition
    along the round trip of UaIdRound.v, since [path_to_id] of
    [id_to_path q] is joined to [q] by a path, not equal to it.
    System: CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId UaIdRound UaContrProp UaRetract UaFiberId UaEquivId.
From Loquat Require CartesianInterval_Conj.Entailment.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

Lemma papp_shift_at r L : tm_dsubst1 r (papp (tm_dshift L) (dvar 0)) = papp L r.
Proof.
  transitivity (papp (tm_dsubst1 r (tm_dshift L)) r); [reflexivity |]. now rewrite tm_dsubst1_shift.
Qed.

Definition id_ext (A : ty) (c : tm) (a : cof) (x q y : tm) : tm :=
  com (ty_dshift (TId A x y)) d0 d1 a (papp (tm_dshift (id_round A y q)) (dvar 0))
    (path_to_id (contr_line A c a x (id_to_path A y q) y)).

Theorem id_ext_typed phi Gamma A c a x q y :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) ->
  has_ty phi Gamma x A -> has_ty phi Gamma y A ->
  has_ty (a :: phi) Gamma q (TId A x y) ->
  has_ty phi Gamma (id_ext A c a x q y) (TId A x y) /\
  tm_eq (a :: phi) Gamma (id_ext A c a x q y) q (TId A x y).
Proof.
  intros HA Hc Hx Hy Hq.
  assert (HAa : wf_ty (a :: phi) Gamma A) by (eapply wf_ty_incl; [exact HA | intros ? ?; simpl; tauto]).
  assert (Hxa : has_ty (a :: phi) Gamma x A) by (eapply has_ty_incl; [exact Hx | intros ? ?; simpl; tauto]).
  assert (Hya : has_ty (a :: phi) Gamma y A) by (eapply has_ty_incl; [exact Hy | intros ? ?; simpl; tauto]).
  pose proof (id_to_path_typed _ _ _ _ _ _ HAa Hxa Hya Hq) as Hp.
  destruct (contr_line_typed _ _ _ _ _ _ _ _ HA Hc Hx Hy Hp) as [Hl El].
  pose proof (path_to_id_typed _ _ _ _ _ _ HA Hx Hy Hl) as Hb.
  pose proof (id_round_typed _ _ _ _ _ _ HAa Hxa Hya Hq) as Hr.
  pose proof (has_ty_papp_shift _ _ _ _ _ _ Hr) as Ht.
  pose proof (Typing.W_id _ _ _ _ _ HA Hx Hy) as HI.
  cbn [Syntax.cshift_ctx] in Ht.
  assert (E0 : tm_eq (a :: phi) Gamma (tm_dsubst1 d0 (papp (tm_dshift (id_round A y q)) (dvar 0)))
      (path_to_id (contr_line A c a x (id_to_path A y q) y)) (ty_dsubst1 d0 (ty_dshift (TId A x y)))).
  { rewrite papp_shift_at, ty_dsubst1_shift.
    pose proof (Typing.E_papp0 _ _ _ _ _ _ Hr) as Er; rewrite ty_dsubst1_shift in Er.
    apply (E_trans _ _ _ _ _ _ Er), E_sym, (path_to_id_eq _ _ _ _ _ _ _ HAa Hxa Hya El). }
  assert (Hb' : has_ty phi Gamma (path_to_id (contr_line A c a x (id_to_path A y q) y))
      (ty_dsubst1 d0 (ty_dshift (TId A x y)))) by (rewrite ty_dsubst1_shift; exact Hb).
  pose proof (Typing.T_com _ _ _ _ d1 _ _ _ (wf_ty_dshift _ _ _ HI) Ht Hb' E0) as HC.
  fold (id_ext A c a x q y) in HC; rewrite ty_dsubst1_shift in HC.
  split; [exact HC |].
  assert (HCa : has_ty (a :: phi) Gamma (id_ext A c a x q y) (ty_dsubst1 d1 (ty_dshift (TId A x y))))
    by (rewrite ty_dsubst1_shift; eapply has_ty_incl; [exact HC | intros ? ?; simpl; tauto]).
  assert (Hen : CartesianInterval_Conj.Entailment.entails (a :: phi) a) by (apply E_hyp; now left).
  pose proof (Typing.E_com_tube _ _ _ _ _ _ _ _ HCa Hen) as Et.
  rewrite papp_shift_at, ty_dsubst1_shift in Et.
  pose proof (Typing.E_papp1 _ _ _ _ _ _ Hr) as Er; rewrite ty_dsubst1_shift in Er.
  exact (E_trans _ _ _ _ _ _ Et Er).
Qed.


(** At [Σ]: contractibility by identity types, extended. *)
Definition contr_id_ext (A : ty) (c : tm) (a : cof) (u : tm) : tm :=
  pair (contr_extend A c a (fst u))
    (lam (id_ext (ty_ren S A) (tm_ren S c) a (tm_ren S (contr_extend A c a (fst u)))
      (app (tm_ren S (snd u)) (var 0)) (var 0))).

Lemma contr_id_ext_typed phi Gamma A c a u :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) ->
  has_ty (a :: phi) Gamma u (contr_id A) ->
  has_ty phi Gamma (contr_id_ext A c a u) (contr_id A) /\
  tm_eq (a :: phi) Gamma (contr_id_ext A c a u) u (contr_id A).
Proof.
  intros HA Hc Hu.
  pose proof (contr_id_wf _ _ _ HA) as HCA; unfold contr_id in HCA, Hu.
  destruct (wf_sigma_inv _ _ _ _ HCA) as [_ HP].
  pose proof (Typing.T_fst _ _ _ _ _ Hu) as Hfu.
  pose proof (Typing.T_snd _ _ _ _ _ Hu) as Hs; rewrite contr_id_snd_ty in Hs.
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
    (ty_ren (Renamings.up_ren S) (TId (ty_ren S A) (tm_ren S (fst u)) (var 0))) _ _ Hs1 Hy1a) as Hq0.
  rewrite ty_subst1_var0_shift in Hq0.
  pose proof (Renaming.tm_eq_ren _ _ _ S _ _ _ (ContextLaws.ren_ok_shift _ _) HC1a Ex) as Ex1.
  assert (EP : ty_eq (a :: phi) (A :: Gamma) (TId (ty_ren S A) (tm_ren S (fst u)) (var 0))
    (TId (ty_ren S A) (tm_ren S x) (var 0))).
  { apply Typing.TE_id; [apply Typing.TE_refl; eapply wf_ty_incl; [exact HA1 | inc_cof] | apply E_sym, Ex1 |
      apply Typing.E_refl, Hy1a]. }
  pose proof (Typing.T_conv _ _ _ _ _ Hq0 EP) as Hq.
  destruct (id_ext_typed _ _ _ _ _ _ _ _ HA1 Hc1 Hx1 Hy1 Hq) as [HL EL].
  set (L := id_ext _ _ _ _ _ _) in *.
  assert (Hl : has_ty phi Gamma (lam L) (TPi A (TId (ty_ren S A) (tm_ren S x) (var 0)))).
  { apply Typing.T_lam; [exact HA | exact (Presupposition.has_ty_wf_ty _ _ _ _ HL) | exact HL]. }
  split.
  - unfold contr_id_ext, contr_id; fold x.
    apply Typing.T_pair; [exact HA | exact HP | exact Hx |].
    rewrite contr_id_snd_ty; exact Hl.
  - assert (HAa : wf_ty (a :: phi) Gamma A) by (eapply wf_ty_incl; [exact HA | inc_cof]).
    assert (HPa : wf_ty (a :: phi) (A :: Gamma) (TPi (ty_ren S A) (TId (ty_ren S (ty_ren S A)) (var 1) (var 0))))
      by (eapply wf_ty_incl; [exact HP | inc_cof]).
    unfold contr_id_ext, contr_id; fold x.
    apply (E_trans _ _ _ (pair (fst u) (snd u))); [| apply E_sym, Typing.E_pair_eta; exact Hu].
    apply Typing.E_pair; [exact HAa | exact HPa | exact Ex |].
    rewrite contr_id_snd_ty.
    assert (Hs' : has_ty (a :: phi) Gamma (snd u) (TPi A (TId (ty_ren S A) (tm_ren S x) (var 0)))).
    { apply (Typing.T_conv _ _ _ _ _ Hs), Typing.TE_pi; [exact HAa | apply Typing.TE_refl, HAa | exact EP]. }
    apply (E_trans _ _ _ (lam (app (tm_ren S (snd u)) (var 0)))); [| apply E_sym, Typing.E_lam_eta, Hs'].
    apply Typing.E_lam; [exact HAa | exact EL].
Qed.

(** Pointwise, at a family over [B] contractible by paths. *)
Definition pi_contr_id_ext (X : ty) (p : tm) (a : cof) (w : tm) : tm :=
  lam (contr_id_ext X (app (tm_ren S p) (var 0)) a (app (tm_ren S w) (var 0))).

Lemma pi_contr_id_ext_typed phi Gamma B X p a w :
  wf_ty phi (B :: Gamma) X -> has_ty phi Gamma p (TPi B (contractible X)) ->
  has_ty (a :: phi) Gamma w (TPi B (contr_id X)) ->
  has_ty phi Gamma (pi_contr_id_ext X p a w) (TPi B (contr_id X)) /\
  tm_eq (a :: phi) Gamma (pi_contr_id_ext X p a w) w (TPi B (contr_id X)).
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
  assert (Hw1 : has_ty (a :: phi) (B :: Gamma) (app (tm_ren S w) (var 0)) (contr_id X)).
  { rewrite <- (ty_subst1_var0_shift (contr_id X)).
    apply (Typing.T_app _ _ (ty_ren S B)); [exact (has_ty_weaken _ _ _ _ _ Hw HC1a) | exact Hva]. }
  destruct (contr_id_ext_typed _ _ _ _ _ _ HX Hp1 Hw1) as [H E].
  pose proof (contr_id_wf _ _ _ HX) as HCX.
  split.
  - apply Typing.T_lam; [exact HB | exact HCX | exact H].
  - assert (HBa : wf_ty (a :: phi) Gamma B) by (eapply wf_ty_incl; [exact HB | inc_cof]).
    apply (E_trans _ _ _ (lam (app (tm_ren S w) (var 0)))); [| apply E_sym, Typing.E_lam_eta, Hw].
    apply Typing.E_lam; [exact HBa | exact E].
Qed.

(** C5's [is_equiv f] as the fibres by identity types contractible by
    paths, fibre by fibre. *)
Definition is_equiv_paths_id (T B : ty) (f p : tm) : tm :=
  lam (fib_contr_paths (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0) (app (tm_ren S p) (var 0))).

Lemma is_equiv_paths_id_typed phi Gamma T B f p :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma p (IdentityEquiv.is_equiv T B f) ->
  has_ty phi Gamma (is_equiv_paths_id T B f p)
    (TPi B (contractible (hfiber_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)))) /\
  wf_ty phi (B :: Gamma) (hfiber_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)).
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
  pose proof (fib_contr_paths_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hv Ha) as Hb.
  split; [| exact (hfiber_id_wf _ _ _ _ _ _ HT1 HB1 Hf1 Hv)].
  apply Typing.T_lam; [exact HB | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hb) | exact Hb].
Qed.

(** At D5's [isEquiv], its ends kept: a partial proof extended, given C5's
    [is_equiv f]. *)
Definition is_equiv_id_ext (T B : ty) (f p : tm) (a : cof) (w : tm) : tm :=
  pi_contr_id_ext (hfiber_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)) (is_equiv_paths_id T B f p) a w.

Theorem is_equiv_id_ext_typed phi Gamma T B f p a w :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma p (IdentityEquiv.is_equiv T B f) -> has_ty (a :: phi) Gamma w (is_equiv_id T B f) ->
  has_ty phi Gamma (is_equiv_id_ext T B f p a w) (is_equiv_id T B f) /\
  tm_eq (a :: phi) Gamma (is_equiv_id_ext T B f p a w) w (is_equiv_id T B f).
Proof.
  intros HT HB Hf Hp Hw.
  destruct (is_equiv_paths_id_typed _ _ _ _ _ _ HT HB Hf Hp) as [Hq HX].
  unfold is_equiv_id in Hw |- *.
  exact (pi_contr_id_ext_typed _ _ _ _ _ _ _ HX Hq Hw).
Qed.
