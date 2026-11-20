(** The contraction of [unglue_fun]'s fiber that extends [f]'s, in C5
    (part (u3a) of docs/plans/d4-d5-cons.md): the line
    [unglue_contr_ext] from [unglue_centre] to any [y] of the fiber
    ([unglue_contr_ext_typed]), UaFiberExtend.v's [fib_glue] at
    [(i = 0) ∨ (i = 1)] with the element of [f]'s fiber at [i] the
    contraction of [f]'s fiber at [y], at [i]; where [a] holds, the
    line is that contraction ([unglue_contr_ext_face]). UaUnglueEquiv.v's
    [unglue_contr] takes Lemma 7's operation there instead, which is
    not [f]'s contraction where [a] holds.

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, footnote 11 (p. 32): the proof of
    Theorem 9 (p. 16) can be given so that it extends [f.2]; the
    footnote points to a formal proof, not read here, and this line is
    written from the paper's Theorem 9 and Lemma 5 (p. 12).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaUnglue UaFiberExtend UaUnglueEquiv
  UaUnglueFace.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing UaTyping DimStability Presupposition.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** ** The contraction extending [f]'s *)

(** The line [i ↦ fib_glue h_i [(i = 0) ↦ centre, (i = 1) ↦ y]], with
    [h_i] the contraction of [f]'s fiber at [y] at [i]. *)
Definition unglue_contr_ext (a : cof) (T : ty) (f : tm) (B : ty) (v y : tm) : tm :=
  plam (fib_glue (cshift a) (tm_dshift f) (ty_dshift B)
    (papp (tm_dshift (app (snd (app (snd f) v)) (pair (fst y) (snd y)))) (dvar 0))
    (tm_dshift v) (cor UaTyping.ua_c0 UaTyping.ua_c1)
    (tsplit UaTyping.ua_c0 (tm_dshift (unglue_centre a f B v)) UaTyping.ua_c1 (tm_dshift y))).

(** Where [a] holds: the parts of the line's element of [f]'s fiber. *)
Lemma unglue_contr_ext_parts phi Gamma a T f B v y :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma y (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  ty_eq (a :: phi) Gamma (hfiber (TGlue a T f B) B (unglue_fun a f) v) (hfiber T B (equiv_fun f) v) /\
  tm_eq (a :: phi) Gamma (unglue_centre a f B v) (fst (app (snd f) v)) (hfiber T B (equiv_fun f) v) /\
  tm_eq (a :: phi) Gamma y (pair (fst y) (snd y)) (hfiber T B (equiv_fun f) v) /\
  has_ty (a :: phi) Gamma (app (snd (app (snd f) v)) (pair (fst y) (snd y)))
    (TPath (ty_dshift (hfiber T B (equiv_fun f) v)) (fst (app (snd f) v)) (pair (fst y) (snd y))).
Proof.
  intros HG Hv Hy; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  assert (HGa : wf_ty (a :: phi) Gamma (TGlue a T f B)) by (eapply wf_ty_incl; [exact HG | inc_cof]).
  assert (Haa : entails (a :: phi) a) by (apply E_hyp; now left).
  assert (Hva := has_ty_cof_weaken _ a _ _ _ Hv); assert (Hya := has_ty_cof_weaken _ a _ _ _ Hy).
  pose proof (unglue_fiber_face _ _ _ _ _ _ _ HGa Haa Hva) as EF.
  pose proof (has_ty_equiv_contr _ _ _ _ _ _ Hf Hva) as Hk.
  destruct (fib_pair_face _ _ _ _ _ _ _ _ HGa Haa Hva Hya) as (HTa & HPa & H1a & H2a).
  assert (Hyf : has_ty (a :: phi) Gamma (pair (fst y) (snd y)) (hfiber T B (equiv_fun f) v)).
  { try rewrite hfiber_def; unfold hfiber; apply Typing.T_pair; try assumption.
    now rewrite hfiber_path_ty. }
  split; [exact EF |]; split; [exact (unglue_centre_face _ _ _ _ _ _ _ HGa Haa Hva) |].
  split; [apply (Typing.E_conv _ _ _ _ _ _ (Typing.E_pair_eta _ _ _ _ _ Hya) EF) |].
  exact (has_ty_contr_path _ _ _ _ _ Hk Hyf).
Qed.

(** The premises of [fib_glue] at the line's dimension. *)
Lemma unglue_contr_ext_prem phi Gamma a T f B v y :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma y (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  has_ty (cor UaTyping.ua_c0 UaTyping.ua_c1 :: cshift_ctx phi) (dshift_ctx Gamma)
    (tsplit UaTyping.ua_c0 (tm_dshift (unglue_centre a f B v)) UaTyping.ua_c1 (tm_dshift y))
    (hfiber (TGlue (cshift a) (ty_dshift T) (tm_dshift f) (ty_dshift B)) (ty_dshift B)
      (unglue_fun (cshift a) (tm_dshift f)) (tm_dshift v)) /\
  has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (papp (tm_dshift (app (snd (app (snd f) v)) (pair (fst y) (snd y)))) (dvar 0))
    (hfiber (ty_dshift T) (ty_dshift B) (equiv_fun (tm_dshift f)) (tm_dshift v)) /\
  tm_eq (cor UaTyping.ua_c0 UaTyping.ua_c1 :: cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (papp (tm_dshift (app (snd (app (snd f) v)) (pair (fst y) (snd y)))) (dvar 0))
    (pair (fst (tsplit UaTyping.ua_c0 (tm_dshift (unglue_centre a f B v)) UaTyping.ua_c1 (tm_dshift y)))
      (snd (tsplit UaTyping.ua_c0 (tm_dshift (unglue_centre a f B v)) UaTyping.ua_c1 (tm_dshift y))))
    (hfiber (ty_dshift T) (ty_dshift B) (equiv_fun (tm_dshift f)) (tm_dshift v)).
Proof.
  intros HG Hv Hy; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  destruct (unglue_contr_ext_parts _ _ _ _ _ _ _ _ HG Hv Hy) as (EF & Ec & Ey & HP).
  pose proof (has_ty_unglue_centre _ _ _ _ _ _ _ HG Hv) as Hc.
  pose proof (hfiber_wf _ _ _ _ _ _ HG HB (has_ty_unglue_fun _ _ _ _ _ _ HG) Hv) as HF.
  set (F := hfiber (TGlue a T f B) B (unglue_fun a f) v) in *.
  set (Ff := hfiber T B (equiv_fun f) v) in *.
  set (k := app (snd f) v) in *; set (yf := pair (fst y) (snd y)) in *.
  set (P := app (snd k) yf) in *.
  set (cen := unglue_centre a f B v) in *.
  pose proof (wf_ty_dshift _ _ _ HF) as HF'.
  pose proof (has_ty_dshift _ _ _ _ Hc) as Hc'; pose proof (has_ty_dshift _ _ _ _ Hy) as Hy'.
  assert (HG' : wf_ty (cshift_ctx phi) (dshift_ctx Gamma)
    (TGlue (cshift a) (ty_dshift T) (tm_dshift f) (ty_dshift B))) by exact (wf_ty_dshift _ _ _ HG).
  pose proof (has_ty_dshift _ _ _ _ Hv) as Hv'.
  (* the facts where [a] holds, under the fresh dimension *)
  assert (EF' : ty_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift F) (ty_dshift Ff))
    by exact (ty_eq_dshift _ _ _ _ EF).
  assert (Ec' : tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift cen) (tm_dshift (fst k))
    (ty_dshift Ff)) by exact (tm_eq_dshift _ _ _ _ _ Ec).
  assert (Ey' : tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift y) (tm_dshift yf)
    (ty_dshift Ff)) by exact (tm_eq_dshift _ _ _ _ _ Ey).
  assert (Hh : has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift P) (dvar 0))
    (ty_dshift Ff)) by exact (has_ty_papp_shift _ _ _ _ _ _ HP).
  pose proof (papp_shift_end0 _ _ _ _ _ _ HP) as E0; pose proof (papp_shift_end1 _ _ _ _ _ _ HP) as E1.
  cbn [cshift_ctx] in E0, E1.
  set (p := cshift_ctx phi) in *; set (G := dshift_ctx Gamma) in *.
  set (c0 := UaTyping.ua_c0) in *; set (c1 := UaTyping.ua_c1) in *.
  set (x := tsplit c0 (tm_dshift cen) c1 (tm_dshift y)).
  assert (Hx : has_ty (cor c0 c1 :: p) G x (ty_dshift F)).
  { apply Typing.T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HF' | inc_cof] |
      eapply has_ty_incl; [exact Hc' | inc_cof] | eapply has_ty_incl; [exact Hy' | inc_cof] |].
    apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply UaTyping.ua_bot.
    all: eapply has_ty_incl; [eassumption | inc_cof]. }
  pose proof (Presupposition.has_ty_wf_ty _ _ _ _ Hh) as HFf'.
  set (Q := (cor c0 c1 :: cshift a :: p)%list).
  assert (HxQ : has_ty Q G x (ty_dshift F)) by (eapply has_ty_incl; [exact Hx | inc_cof]).
  assert (Exe : tm_eq Q G x (pair (fst x) (snd x)) (ty_dshift Ff)).
  { apply (Typing.E_conv _ _ _ _ _ _ (Typing.E_pair_eta _ _ _ _ _ HxQ)).
    apply (ty_eq_cof_le _ _ _ _ EF'), cof_le_incl; inc_cof. }
  assert (Hxe : has_ty Q G (pair (fst x) (snd x)) (ty_dshift Ff))
    by exact (proj2 (Presupposition.tm_eq_has_ty _ _ _ _ _ Exe)).
  assert (Eh0 : tm_eq Q G (papp (tm_dshift P) (dvar 0)) (pair (fst x) (snd x)) (ty_dshift Ff)).
  { apply (tm_eq_or _ _ c0 c1); [apply E_hyp; now left | eapply wf_ty_incl; [exact HFf' | inc_cof] |
      eapply has_ty_incl; [exact Hh | inc_cof] | exact Hxe | |].
    - apply (E_trans _ _ _ (tm_dshift (fst k))); [eapply tm_eq_incl; [exact E0 | inc_cof] |].
      apply (E_trans _ _ _ (tm_dshift cen)); [apply E_sym; eapply tm_eq_incl; [exact Ec' | inc_cof] |].
      apply (E_trans _ _ _ x); [| eapply tm_eq_incl; [exact Exe | inc_cof]].
      apply (Typing.E_conv _ _ _ _ (ty_dshift F)); [| apply (ty_eq_cof_le _ _ _ _ EF'), cof_le_incl; inc_cof].
      apply E_sym, E_split_l; [eapply has_ty_incl; [exact HxQ | inc_cof] | apply E_hyp; now left].
    - apply (E_trans _ _ _ (tm_dshift yf)); [eapply tm_eq_incl; [exact E1 | inc_cof] |].
      apply (E_trans _ _ _ (tm_dshift y)); [apply E_sym; eapply tm_eq_incl; [exact Ey' | inc_cof] |].
      apply (E_trans _ _ _ x); [| eapply tm_eq_incl; [exact Exe | inc_cof]].
      apply (Typing.E_conv _ _ _ _ (ty_dshift F)); [| apply (ty_eq_cof_le _ _ _ _ EF'), cof_le_incl; inc_cof].
      apply E_sym, E_split_r; [eapply has_ty_incl; [exact HxQ | inc_cof] | apply E_hyp; now left]. }
  unfold F in Hx; rewrite unglue_fiber_dshift in Hx.
  unfold Ff in Hh, Eh0; rewrite equiv_fiber_dshift in Hh, Eh0.
  exact (Logic.conj Hx (Logic.conj Hh Eh0)).
Qed.

Lemma unglue_contr_ext_typed phi Gamma a T f B v y :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma y (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  has_ty phi Gamma (unglue_contr_ext a T f B v y)
    (TPath (ty_dshift (hfiber (TGlue a T f B) B (unglue_fun a f) v)) (unglue_centre a f B v) y).
Proof.
  intros HG Hv Hy; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  destruct (unglue_contr_ext_prem _ _ _ _ _ _ _ _ HG Hv Hy) as (Hx & Hh & Eh0).
  pose proof (hfiber_wf _ _ _ _ _ _ HG HB (has_ty_unglue_fun _ _ _ _ _ _ HG) Hv) as HF.
  assert (HG' : wf_ty (cshift_ctx phi) (dshift_ctx Gamma)
    (TGlue (cshift a) (ty_dshift T) (tm_dshift f) (ty_dshift B))) by exact (wf_ty_dshift _ _ _ HG).
  pose proof (has_ty_dshift _ _ _ _ Hv) as Hv'.
  set (F := hfiber (TGlue a T f B) B (unglue_fun a f) v) in *.
  set (cen := unglue_centre a f B v) in *.
  set (p := cshift_ctx phi) in *; set (G := dshift_ctx Gamma) in *.
  set (c0 := UaTyping.ua_c0) in *; set (c1 := UaTyping.ua_c1) in *.
  set (x := tsplit c0 (tm_dshift cen) c1 (tm_dshift y)) in *.
  destruct (fib_glue_typed _ _ _ _ _ _ _ _ _ _ HG' Hv' Hx Hh Eh0) as [Hb Eb].
  rewrite <- unglue_fiber_dshift in Hb, Eb, Hx; fold F in Hb, Eb, Hx.
  set (b := fib_glue _ _ _ _ _ _ x) in *.
  assert (Hend : forall r, entails phi (cor (ceq r d0) (ceq r d1)) ->
    has_ty phi Gamma (tsplit (ceq r d0) cen (ceq r d1) y) F /\
    tm_eq phi Gamma (tm_dsubst1 r b) (tsplit (ceq r d0) cen (ceq r d1) y) F).
  { intros r Hr.
    pose proof (proj1 (proj2 (proj2 DimStability.judg_dsubst)) _ _ _ _ Hx (dscons r dvar)) as Hx0.
    pose proof (proj2 (proj2 (proj2 (proj2 DimStability.judg_dsubst))) _ _ _ _ _ Eb (dscons r dvar)) as Eb0.
    unfold p, G in Hx0, Eb0; cbn [List.map] in Hx0, Eb0; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in Hx0, Eb0.
    assert (Ex : Syntax.tm_dsubst (dscons r dvar) x = tsplit (ceq r d0) cen (ceq r d1) y).
    { unfold x, c0, c1, UaTyping.ua_c0, UaTyping.ua_c1, tsplit.
      cbn [Syntax.tm_dsubst Syntax.csubst Syntax.dsubst dscons].
      now rewrite !UaTyping.ua_dsubst1_shift. }
    assert (Ec0 : Syntax.csubst (dscons r dvar) (cor c0 c1) = cor (ceq r d0) (ceq r d1)) by reflexivity.
    change (Syntax.ty_dsubst (dscons r dvar) (ty_dshift F)) with (ty_dsubst1 r (ty_dshift F)) in Hx0, Eb0.
    change (Syntax.tm_dsubst (dscons r dvar) b) with (tm_dsubst1 r b) in Eb0.
    rewrite ty_dsubst1_shift, Ex, Ec0 in Hx0, Eb0.
    split; [exact (has_ty_cof_le _ _ _ _ Hx0 _ (cof_le_cut _ _ Hr)) |].
    exact (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Eb0 (cof_le_cut _ _ Hr)). }
  assert (H0 : entails phi (cor (ceq d0 d0) (ceq d0 d1))).
  { apply (CartesianInterval_Conj.Stability.entails_le nil); [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
    apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? []. }
  assert (H1 : entails phi (cor (ceq d1 d0) (ceq d1 d1))).
  { apply (CartesianInterval_Conj.Stability.entails_le nil); [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
    apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? []. }
  change (has_ty phi Gamma (plam b) (TPath (ty_dshift F) cen y)).
  apply Typing.T_plam; [exact (wf_ty_dshift _ _ _ HF) | exact Hb | |]; rewrite ty_dsubst1_shift.
  - destruct (Hend d0 H0) as [Hs E].
    apply (E_trans _ _ _ _ _ _ E), E_split_l; [exact Hs | apply CartesianInterval_Conj.Entailment.E_refl].
  - destruct (Hend d1 H1) as [Hs E].
    apply (E_trans _ _ _ _ _ _ E), E_split_r; [exact Hs | apply CartesianInterval_Conj.Entailment.E_refl].
Qed.

(** Where [a] holds, the line is the contraction of [f]'s fiber. *)
Lemma unglue_contr_ext_face phi Gamma a T f B v y :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> has_ty phi Gamma v B ->
  has_ty phi Gamma y (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  tm_eq phi Gamma (unglue_contr_ext a T f B v y) (app (snd (app (snd f) v)) (pair (fst y) (snd y)))
    (TPath (ty_dshift (hfiber T B (equiv_fun f) v)) (fst (app (snd f) v)) (pair (fst y) (snd y))).
Proof.
  intros HG Ha Hv Hy; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  destruct (unglue_contr_ext_parts _ _ _ _ _ _ _ _ HG Hv Hy) as (EF & Ec & Ey & HP).
  destruct (unglue_contr_ext_prem _ _ _ _ _ _ _ _ HG Hv Hy) as (Hx & Hh & Eh0).
  pose proof (unglue_contr_ext_typed _ _ _ _ _ _ _ _ HG Hv Hy) as HL.
  pose proof (cof_le_cut _ _ Ha) as Hle.
  pose proof (ty_eq_cof_le _ _ _ _ EF _ Hle) as EF1.
  pose proof (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Ec Hle) as Ec1.
  pose proof (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Ey Hle) as Ey1.
  pose proof (has_ty_cof_le _ _ _ _ HP _ Hle) as HP1.
  assert (HG' : wf_ty (cshift_ctx phi) (dshift_ctx Gamma)
    (TGlue (cshift a) (ty_dshift T) (tm_dshift f) (ty_dshift B))) by exact (wf_ty_dshift _ _ _ HG).
  pose proof (has_ty_dshift _ _ _ _ Hv) as Hv'.
  assert (Ha' : entails (cshift_ctx phi) (cshift a)).
  { apply (CartesianInterval_Conj.Stability.entails_le (cshift a :: cshift_ctx phi));
      [apply E_hyp; now left | exact (CartesianInterval_Conj.Stability.cof_le_shift _ _ Hle)]. }
  set (F := hfiber (TGlue a T f B) B (unglue_fun a f) v) in *.
  set (Ff := hfiber T B (equiv_fun f) v) in *.
  set (P := app (snd (app (snd f) v)) (pair (fst y) (snd y))) in *.
  apply (E_trans _ _ _ (plam (papp (tm_dshift P) (dvar 0)))); [| apply E_sym, Typing.E_path_eta; exact HP1].
  unfold unglue_contr_ext; fold P; apply Typing.E_plam.
  - apply (Typing.T_conv _ _ _ _ _ HL), Typing.TE_path.
    + exact (ty_eq_dshift _ _ _ _ EF1).
    + rewrite ty_dsubst1_shift; apply (Typing.E_conv _ _ _ _ Ff); [exact Ec1 | apply Typing.TE_sym; exact EF1].
    + rewrite ty_dsubst1_shift; apply (Typing.E_conv _ _ _ _ Ff); [exact Ey1 | apply Typing.TE_sym; exact EF1].
  - unfold Ff; rewrite equiv_fiber_dshift.
    assert (HGc : wf_ty (cor UaTyping.ua_c0 UaTyping.ua_c1 :: cshift_ctx phi) (dshift_ctx Gamma)
      (TGlue (cshift a) (ty_dshift T) (tm_dshift f) (ty_dshift B))) by (eapply wf_ty_incl; [exact HG' | inc_cof]).
    destruct (fib_parts _ _ _ _ _ _ _ _ HGc (has_ty_cof_weaken _ _ _ _ _ Hv') Hx) as (_ & H2 & _).
    destruct (fib_glue_eqs _ _ _ _ _ _ _ _ _ _ HG' Hv' Hx Eh0) as [_ Eh].
    unfold fib_glue; exact (wglue_pair_face _ _ _ _ _ _ _ _ _ _ _ HG' Ha' Hh Hv' H2 Eh).
Qed.
