(** A proof that a type is contractible extends a partial one, in C5
    (part (u4a) of docs/plans/d4-d5-cons.md): from [c : contractible A]
    and [u], a proof on a cofibration [a], a proof [contr_ext A c a u]
    of [contractible A] equal to [u] where [a] holds
    ([contr_ext_typed]); pointwise, the same at a family of contractible
    types ([pi_contr_ext_typed]) and at [is_equiv]
    ([is_equiv_ext_typed]). Its centre is LibCubical's [contr_extend]
    of [u]'s, and its path to each [y] is [contr_extend] on
    [a ∨ ((j = 0) ∨ (j = 1))] of [u]'s path where [a] holds and the ends
    at [j = 0] and [j = 1] ([contr_line], [contr_line_typed]): a
    relative form of contractibility being a proposition, which part
    (u4b) uses to give a line of proofs of [is_equiv] its ends.

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §5.1 (p. 12): the operation
    [contr p [φ ↦ u]], and the proof of Lemma 5, which builds a path
    from [contr []] to [y] as [⟨i⟩ contr [(i = 0) ∨ (i = 1) ↦ u]].
    Differences: the operation is applied to a given proof [c] with the
    partial proof's parts added to its cofibration, so that the result
    extends them; the disjunctions are split with [tsplit].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaUnglueFace.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing UaTyping UaUnglueEquiv DimStability
  Presupposition CofStability ComGlueLaws KanSystems Renaming IdentityEquivTyping ContextLaws SubstLaws.
From Loquat Require CartesianInterval_Conj.Syntax CartesianInterval_Conj.Stability
  CartesianInterval_Conj.Decision CartesianInterval_Conj.Entailment.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** ** A contraction's path, extended *)

(** The line [j ↦ contr c [a ∨ (j = 0) ∨ (j = 1) ↦ [a ↦ q j, (j = 0) ↦ x, (j = 1) ↦ y]]]:
    a path from [x] to [y] that is [q] where [a] holds. *)
Definition contr_line (A : ty) (c : tm) (a : cof) (x q y : tm) : tm :=
  plam (contr_extend (ty_dshift A) (tm_dshift c) (cor (cshift a) (cor UaTyping.ua_c0 UaTyping.ua_c1))
    (tsplit (cshift a) (papp (tm_dshift q) (dvar 0)) (cor UaTyping.ua_c0 UaTyping.ua_c1)
      (tsplit UaTyping.ua_c0 (tm_dshift x) UaTyping.ua_c1 (tm_dshift y)))).

Lemma contr_line_typed phi Gamma A c a x q y :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) ->
  has_ty phi Gamma x A -> has_ty phi Gamma y A ->
  has_ty (a :: phi) Gamma q (TPath (ty_dshift A) x y) ->
  has_ty phi Gamma (contr_line A c a x q y) (TPath (ty_dshift A) x y) /\
  tm_eq (a :: phi) Gamma (contr_line A c a x q y) q (TPath (ty_dshift A) x y).
Proof.
  intros HA Hc Hx Hy Hq.
  pose proof (wf_ty_dshift _ _ _ HA) as HA'.
  pose proof (has_ty_dshift _ _ _ _ Hc) as Hc'.
  assert (Hc'' : has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift c) (contractible (ty_dshift A))).
  { unfold contractible, ty_dshift, Syntax.ty_dshift in *; rewrite <- ComGlueLaws.ty_dsubst_contractible; exact Hc'. }
  clear Hc'; rename Hc'' into Hc'.
  pose proof (has_ty_dshift _ _ _ _ Hx) as Hx'; pose proof (has_ty_dshift _ _ _ _ Hy) as Hy'.
  pose proof (has_ty_papp_shift _ _ _ _ _ _ Hq) as Hh.
  pose proof (papp_shift_end0 _ _ _ _ _ _ Hq) as E0; pose proof (papp_shift_end1 _ _ _ _ _ _ Hq) as E1.
  cbn [cshift_ctx] in Hh, E0, E1.
  set (p := cshift_ctx phi) in *; set (G := dshift_ctx Gamma) in *.
  set (c0 := UaTyping.ua_c0) in *; set (c1 := UaTyping.ua_c1) in *.
  set (h := papp (tm_dshift q) (dvar 0)) in *.
  set (X := tsplit c0 (tm_dshift x) c1 (tm_dshift y)).
  assert (HX : has_ty (cor c0 c1 :: p) G X (ty_dshift A)).
  { apply Typing.T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HA' | inc_cof] |
      eapply has_ty_incl; [exact Hx' | inc_cof] | eapply has_ty_incl; [exact Hy' | inc_cof] |].
    apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply UaTyping.ua_bot.
    all: eapply has_ty_incl; [eassumption | inc_cof]. }
  set (U := tsplit (cshift a) h (cor c0 c1) X).
  assert (HU : has_ty (cor (cshift a) (cor c0 c1) :: p) G U (ty_dshift A)).
  { apply Typing.T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HA' | inc_cof] |
      eapply has_ty_incl; [exact Hh | inc_cof] | eapply has_ty_incl; [exact HX | inc_cof] |].
    apply (CofStability.tm_eq_or _ _ c0 c1); [apply E_hyp; now left | eapply wf_ty_incl; [exact HA' | inc_cof] |
      eapply has_ty_incl; [exact Hh | inc_cof] | eapply has_ty_incl; [exact HX | inc_cof] | |].
    - apply (E_trans _ _ _ (tm_dshift x)); [eapply tm_eq_incl; [exact E0 | inc_cof] |].
      apply E_sym, E_split_l; [eapply has_ty_incl; [exact HX | inc_cof] | apply E_hyp; now left].
    - apply (E_trans _ _ _ (tm_dshift y)); [eapply tm_eq_incl; [exact E1 | inc_cof] |].
      apply E_sym, E_split_r; [eapply has_ty_incl; [exact HX | inc_cof] | apply E_hyp; now left]. }
  destruct (has_ty_contr_extend _ _ _ _ _ _ HA' Hc' HU) as [Hb Eb].
  set (b := contr_extend (ty_dshift A) (tm_dshift c) (cor (cshift a) (cor c0 c1)) U) in *.
  assert (Hend : forall r, entails phi (cor (ceq r d0) (ceq r d1)) ->
    has_ty phi Gamma (tsplit (ceq r d0) x (ceq r d1) y) A /\
    tm_eq phi Gamma (tm_dsubst1 r b) (tsplit (ceq r d0) x (ceq r d1) y) A).
  { intros r Hr.
    pose proof (proj2 (proj2 (proj2 (proj2 DimStability.judg_dsubst))) _ _ _ _ _ Eb (dscons r dvar)) as Eb0.
    unfold p, G in Eb0; cbn [List.map] in Eb0; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in Eb0.
    assert (EX : Syntax.tm_dsubst (dscons r dvar) X = tsplit (ceq r d0) x (ceq r d1) y).
    { unfold X, c0, c1, UaTyping.ua_c0, UaTyping.ua_c1, tsplit.
      cbn [Syntax.tm_dsubst Syntax.csubst Syntax.dsubst dscons].
      now rewrite !UaTyping.ua_dsubst1_shift. }
    assert (EU : Syntax.tm_dsubst (dscons r dvar) U
      = tsplit a (Syntax.tm_dsubst (dscons r dvar) h) (cor (ceq r d0) (ceq r d1)) (tsplit (ceq r d0) x (ceq r d1) y)).
    { transitivity (tsplit (CartesianInterval_Conj.Syntax.csubst1 r (cshift a)) (Syntax.tm_dsubst (dscons r dvar) h)
        (cor (ceq r d0) (ceq r d1)) (Syntax.tm_dsubst (dscons r dvar) X)); [reflexivity |]. now rewrite CartesianInterval_Conj.Syntax.csubst1_shift, EX. }
    assert (Ec : Syntax.csubst (dscons r dvar) (cor (cshift a) (cor c0 c1)) = cor a (cor (ceq r d0) (ceq r d1))).
    { transitivity (cor (CartesianInterval_Conj.Syntax.csubst1 r (cshift a)) (cor (ceq r d0) (ceq r d1))); [reflexivity |]. now rewrite CartesianInterval_Conj.Syntax.csubst1_shift. }
    change (tm_eq (Syntax.csubst (dscons r dvar) (cor (cshift a) (cor c0 c1)) :: phi) Gamma (tm_dsubst1 r b)
      (Syntax.tm_dsubst (dscons r dvar) U) (ty_dsubst1 r (ty_dshift A))) in Eb0.
    rewrite Ec, EU, ty_dsubst1_shift in Eb0.
    pose proof (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Eb0
      (cof_le_cut _ _ (CartesianInterval_Conj.Entailment.E_or_r _ _ _ Hr))) as E.
    pose proof (proj2 (Presupposition.tm_eq_has_ty _ _ _ _ _ E)) as HS.
    pose proof (E_split_r _ _ _ _ _ _ _ HS Hr) as ES.
    pose proof (proj2 (Presupposition.tm_eq_has_ty _ _ _ _ _ ES)) as HS'.
    split; [exact HS' | exact (E_trans _ _ _ _ _ _ E ES)]. }
  assert (H0 : entails phi (cor (ceq d0 d0) (ceq d0 d1))).
  { apply (CartesianInterval_Conj.Stability.entails_le nil); [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
    apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? []. }
  assert (H1 : entails phi (cor (ceq d1 d0) (ceq d1 d1))).
  { apply (CartesianInterval_Conj.Stability.entails_le nil); [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
    apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? []. }
  assert (HL : has_ty phi Gamma (plam b) (TPath (ty_dshift A) x y)).
  { apply Typing.T_plam; [exact HA' | exact Hb | |]; rewrite ty_dsubst1_shift.
    - destruct (Hend d0 H0) as [Hs E].
      apply (E_trans _ _ _ _ _ _ E), E_split_l; [exact Hs | apply CartesianInterval_Conj.Entailment.E_refl].
    - destruct (Hend d1 H1) as [Hs E].
      apply (E_trans _ _ _ _ _ _ E), E_split_r; [exact Hs | apply CartesianInterval_Conj.Entailment.E_refl]. }
  split; [exact HL |].
  (* where [a] holds, the line is [q] *)
  assert (Ea : tm_eq (cshift a :: p) G b h (ty_dshift A)).
  { assert (Hle : cof_le (cshift a :: p) (cor (cshift a) (cor c0 c1) :: p)).
    { apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof |].
      apply CartesianInterval_Conj.Entailment.E_or_l, E_hyp; now left. }
    apply (E_trans _ _ _ U); [exact (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Eb Hle) |].
    apply E_split_l; [exact (has_ty_cof_le _ _ _ _ HU _ Hle) | apply E_hyp; now left]. }
  apply (E_trans _ _ _ (plam (papp (tm_dshift q) (dvar 0)))).
  - apply E_plam; [eapply has_ty_incl; [exact HL | inc_cof] |]; cbn [cshift_ctx]; exact Ea.
  - apply E_sym, Typing.E_path_eta, Hq.
Qed.

(** ** Contractibility, extended *)

(** The centre [contr c [a ↦ u.1]] and, to each [y], the line above
    from it to [y] that is [u.2 y] where [a] holds. *)
Definition contr_ext (A : ty) (c : tm) (a : cof) (u : tm) : tm :=
  pair (contr_extend A c a (fst u))
    (lam (contr_line (ty_ren S A) (tm_ren S c) a (tm_ren S (contr_extend A c a (fst u)))
      (app (snd (tm_ren S u)) (var 0)) (var 0))).

Lemma contr_ext_typed phi Gamma A c a u :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) ->
  has_ty (a :: phi) Gamma u (contractible A) ->
  has_ty phi Gamma (contr_ext A c a u) (contractible A) /\
  tm_eq (a :: phi) Gamma (contr_ext A c a u) u (contractible A).
Proof.
  intros HA Hc Hu.
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HA) as HCA.
  assert (Hfu : has_ty (a :: phi) Gamma (fst u) A).
  { unfold contractible, Equivalences.contractible in Hu; exact (Typing.T_fst _ _ _ _ _ Hu). }
  destruct (has_ty_contr_extend _ _ _ _ _ _ HA Hc Hfu) as [Hx Ex].
  set (x := contr_extend A c a (fst u)) in *.
  assert (HC1 : wf_ctx phi (A :: Gamma)) by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA]).
  assert (HC1a : wf_ctx (a :: phi) (A :: Gamma)) by exact (Renaming.wf_ctx_cof_weaken _ _ _ HC1).
  pose proof (wf_ty_weaken _ _ _ _ HA HC1) as HA1.
  pose proof (has_ty_weaken _ _ _ _ _ Hc HC1) as Hc1; rewrite ComGlueLaws.ty_ren_contractible in Hc1.
  pose proof (has_ty_weaken _ _ _ _ _ Hx HC1) as Hx1.
  assert (Hy1 : has_ty phi (A :: Gamma) (var 0) (ty_ren S A)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (has_ty_weaken _ _ _ _ _ Hu HC1a) as Hu1; rewrite ComGlueLaws.ty_ren_contractible in Hu1.
  assert (Hy1a : has_ty (a :: phi) (A :: Gamma) (var 0) (ty_ren S A)) by (apply Typing.T_var; [exact HC1a | constructor]).
  pose proof (has_ty_contr_path _ _ _ _ _ Hu1 Hy1a) as Hq0.
  pose proof (Renaming.tm_eq_ren _ _ _ S _ _ _ (ContextLaws.ren_ok_shift _ _) HC1a Ex) as Ex1.
  assert (EP : ty_eq (a :: phi) (A :: Gamma) (TPath (ty_dshift (ty_ren S A)) (fst (tm_ren S u)) (var 0))
    (TPath (ty_dshift (ty_ren S A)) (tm_ren S x) (var 0))).
  { apply Typing.TE_path; rewrite ?ty_dsubst1_shift.
    - apply Typing.TE_refl, wf_ty_dshift; eapply wf_ty_incl; [exact HA1 | inc_cof].
    - apply E_sym; change (tm_ren S (fst u)) with (fst (tm_ren S u)) in Ex1; exact Ex1.
    - apply Typing.E_refl, Hy1a. }
  assert (Hq : has_ty (a :: phi) (A :: Gamma) (app (snd (tm_ren S u)) (var 0))
    (TPath (ty_dshift (ty_ren S A)) (tm_ren S x) (var 0))) by exact (Typing.T_conv _ _ _ _ _ Hq0 EP).
  destruct (contr_line_typed _ _ _ _ _ _ _ _ HA1 Hc1 Hx1 Hy1 Hq) as [HL EL].
  set (L := contr_line _ _ _ _ _ _) in *.
  pose proof HCA as HCA'; unfold contractible, Equivalences.contractible in HCA'.
  destruct (wf_sigma_inv _ _ _ _ HCA') as [_ HP].
  assert (Hl : has_ty phi Gamma (lam L) (TPi A (TPath (ty_dshift (ty_ren S A)) (tm_ren S x) (var 0)))).
  { apply Typing.T_lam; [exact HA | exact (Presupposition.has_ty_wf_ty _ _ _ _ HL) | exact HL]. }
  split.
  - unfold contr_ext, contractible, Equivalences.contractible; fold x.
    apply Typing.T_pair; [exact HA | exact HP | exact Hx |].
    rewrite <- UaUnglueEquiv.contr_snd_ty; exact Hl.
  - assert (HAa : wf_ty (a :: phi) Gamma A) by (eapply wf_ty_incl; [exact HA | inc_cof]).
    assert (HPa : wf_ty (a :: phi) (A :: Gamma) (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))))
      by (eapply wf_ty_incl; [exact HP | inc_cof]).
    pose proof Hu as Hu'; unfold contractible, Equivalences.contractible in Hu'.
    unfold contr_ext; fold x.
    apply (E_trans _ _ _ (pair (fst u) (snd u))); [| apply E_sym, Typing.E_pair_eta; exact Hu'].
    unfold contractible, Equivalences.contractible.
    apply Typing.E_pair; [exact HAa | exact HPa | exact Ex |].
    rewrite <- UaUnglueEquiv.contr_snd_ty.
    pose proof (Typing.T_snd _ _ _ _ _ Hu') as Hs; rewrite <- UaUnglueEquiv.contr_snd_ty in Hs.
    assert (Hs' : has_ty (a :: phi) Gamma (snd u) (TPi A (TPath (ty_dshift (ty_ren S A)) (tm_ren S x) (var 0)))).
    { apply (Typing.T_conv _ _ _ _ _ Hs), Typing.TE_pi; [exact HAa | apply Typing.TE_refl, HAa |].
      change (tm_ren S (fst u)) with (fst (tm_ren S u)); exact EP. }
    apply (E_trans _ _ _ (lam (app (tm_ren S (snd u)) (var 0)))); [| apply E_sym, Typing.E_lam_eta, Hs'].
    apply Typing.E_lam; [exact HAa |].
    change (tm_ren S (snd u)) with (snd (tm_ren S u)); exact EL.
Qed.

(** Pointwise, at a family of contractible types over [B]. *)
Definition pi_contr_ext (X : ty) (p : tm) (a : cof) (w : tm) : tm :=
  lam (contr_ext X (app (tm_ren S p) (var 0)) a (app (tm_ren S w) (var 0))).

Lemma pi_contr_ext_typed phi Gamma B X p a w :
  wf_ty phi (B :: Gamma) X -> has_ty phi Gamma p (TPi B (contractible X)) ->
  has_ty (a :: phi) Gamma w (TPi B (contractible X)) ->
  has_ty phi Gamma (pi_contr_ext X p a w) (TPi B (contractible X)) /\
  tm_eq (a :: phi) Gamma (pi_contr_ext X p a w) w (TPi B (contractible X)).
Proof.
  intros HX Hp Hw.
  pose proof (wf_ty_wf_ctx _ _ _ HX) as HC1.
  assert (HB : wf_ty phi Gamma B) by (inversion HC1; assumption).
  assert (HC1a : wf_ctx (a :: phi) (B :: Gamma)) by exact (Renaming.wf_ctx_cof_weaken _ _ _ HC1).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  assert (Hva : has_ty (a :: phi) (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1a | constructor]).
  assert (Hp1 : has_ty phi (B :: Gamma) (app (tm_ren S p) (var 0)) (contractible X)).
  { rewrite <- (SubstLaws.ty_subst1_var0_shift (contractible X)).
    apply (Typing.T_app _ _ (ty_ren S B)); [exact (has_ty_weaken _ _ _ _ _ Hp HC1) | exact Hv]. }
  assert (Hw1 : has_ty (a :: phi) (B :: Gamma) (app (tm_ren S w) (var 0)) (contractible X)).
  { rewrite <- (SubstLaws.ty_subst1_var0_shift (contractible X)).
    apply (Typing.T_app _ _ (ty_ren S B)); [exact (has_ty_weaken _ _ _ _ _ Hw HC1a) | exact Hva]. }
  destruct (contr_ext_typed _ _ _ _ _ _ HX Hp1 Hw1) as [H E].
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HX) as HCX.
  split.
  - apply Typing.T_lam; [exact HB | exact HCX | exact H].
  - assert (HBa : wf_ty (a :: phi) Gamma B) by (eapply wf_ty_incl; [exact HB | inc_cof]).
    apply (E_trans _ _ _ (lam (app (tm_ren S w) (var 0)))); [| apply E_sym, Typing.E_lam_eta, Hw].
    apply Typing.E_lam; [exact HBa | exact E].
Qed.

(** At [is_equiv]: a proof that [f] is an equivalence extends a partial one. *)
Definition is_equiv_ext (T B : ty) (f p : tm) (a : cof) (w : tm) : tm :=
  pi_contr_ext (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)) p a w.

Lemma is_equiv_ext_typed phi Gamma T B f p a w :
  has_ty phi Gamma p (is_equiv T B f) -> has_ty (a :: phi) Gamma w (is_equiv T B f) ->
  has_ty phi Gamma (is_equiv_ext T B f p a w) (is_equiv T B f) /\
  tm_eq (a :: phi) Gamma (is_equiv_ext T B f p a w) w (is_equiv T B f).
Proof.
  intros Hp Hw; unfold is_equiv, IdentityEquiv.is_equiv in Hp, Hw |- *.
  pose proof (Presupposition.has_ty_wf_ty _ _ _ _ Hp) as H.
  destruct (wf_pi_inv _ _ _ _ H) as [_ HC].
  unfold contractible, Equivalences.contractible in HC.
  destruct (wf_sigma_inv _ _ _ _ HC) as [HX _].
  exact (pi_contr_ext_typed _ _ _ _ _ _ _ HX Hp Hw).
Qed.
