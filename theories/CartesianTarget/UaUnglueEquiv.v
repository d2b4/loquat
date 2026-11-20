(** Lemma 7's converse at [unglue] in C5, its second half (part (u2b)
    of docs/plans/d4-d5-cons.md): [unglue] is an equivalence from the
    Glue type [TGlue a T f B] to its base [B] ([unglue_equiv_typed]).
    The proof [unglue_is_equiv] takes at each [v : B] the centre
    [unglue_centre] of UaUnglue.v and, to each [y] in the fiber over
    [v], the line [unglue_contr] ([unglue_contr_typed]): at a fresh
    dimension [i], UaFiberExtend.v's [fib_extend] at the partial element
    [(i = 0) ↦ centre, (i = 1) ↦ y], on one cofibration, the disjunction
    of the two faces, split over it as UaTyping.v's line of [ua] is.

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, Theorem 9 (p. 16), by the converse of
    Lemma 7 (p. 13), which follows from Lemma 5 (p. 12): the path
    [⟨i⟩ contr [φ ↦ u]] with [φ = (i = 0) ∨ (i = 1)] and
    [u = [(i = 0) ↦ x, (i = 1) ↦ y]]. Difference: the paper's centre
    [x] is [contr []], the operation at the empty system; here it is
    [unglue_centre], built from the centre of [f]'s fiber.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaWeakGlue UaUnglue UaFiberExtend.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing UaTyping DimStability ComGlueLaws
  ComLaws IsEquivTyping Presupposition.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** ** Substitution laws *)

Lemma unglue_fun_ren xi a f : tm_ren xi (unglue_fun a f) = unglue_fun a (tm_ren xi f).
Proof. unfold unglue_fun; cbn; now rewrite tm_ren_up_shift. Qed.

(** The centre of UaUnglue.v under a renaming. *)
Lemma unglue_centre_ren xi a f B v :
  tm_ren xi (unglue_centre a f B v) = unglue_centre a (tm_ren xi f) (ty_ren xi B) (tm_ren xi v).
Proof.
  unfold unglue_centre, wglue_path, wglue_path_line, glue, pair, fst, snd, app, com, tsplit, papp, plam, abort,
    tm_ren, ty_ren, fill.
  cbn [Syntax.tm_ren Syntax.ty_ren]; rewrite Loquat.CartesianTarget.ComLaws.tm_ren_fill.
  cbn [Syntax.tm_ren Syntax.ty_ren]; rewrite ?ty_ren_dshift, ?tm_ren_dshift.
  cbn [Syntax.tm_ren Syntax.ty_ren]; reflexivity.
Qed.

(** The type of a contraction's second component at its centre [c]. *)
Lemma contr_snd_ty X c :
  TPi X (TPath (ty_dshift (ty_ren S X)) (tm_ren S c) (var 0))
  = ty_subst1 c (TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0))).
Proof.
  rewrite ty_subst1_pi_shift; unfold TPath, ty_dshift, ty_ren, tm_ren, var, ty_subst.
  cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite ty_subst_dshift, ty_subst_up_shift.
  change (Syntax.ty_subst (Syntax.scons c Syntax.var) (Syntax.ty_ren S X)) with (ty_subst1 c (ty_ren S X)).
  rewrite ty_subst1_shift; reflexivity.
Qed.

Lemma unglue_fun_dshift a f : tm_dshift (unglue_fun a f) = unglue_fun (cshift a) (tm_dshift f).
Proof. unfold unglue_fun; cbn; now rewrite tm_ren_dshift. Qed.

(** The fiber of [unglue_fun] under a fresh dimension. *)
Lemma unglue_fiber_dshift a T f B v :
  ty_dshift (hfiber (TGlue a T f B) B (unglue_fun a f) v)
  = hfiber (TGlue (cshift a) (ty_dshift T) (tm_dshift f) (ty_dshift B)) (ty_dshift B)
      (unglue_fun (cshift a) (tm_dshift f)) (tm_dshift v).
Proof.
  transitivity (Syntax.ty_dsubst Syntax.dshift (Equivalences.hfiber (TGlue a T f B) B (unglue_fun a f) v));
    [reflexivity |].
  rewrite ComGlueLaws.ty_dsubst_hfiber, <- unglue_fun_dshift; reflexivity.
Qed.

(** ** The contraction of the fiber *)

(** The line [i ↦ fib_extend [(i = 0) ↦ centre, (i = 1) ↦ y]]. *)
Definition unglue_contr (a : cof) (T : ty) (f : tm) (B : ty) (v y : tm) : tm :=
  plam (fib_extend (cshift a) (ty_dshift T) (tm_dshift f) (ty_dshift B) (tm_dshift v)
    (cor UaTyping.ua_c0 UaTyping.ua_c1)
    (tsplit UaTyping.ua_c0 (tm_dshift (unglue_centre a f B v)) UaTyping.ua_c1 (tm_dshift y))).

Lemma unglue_contr_typed phi Gamma a T f B v y :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma y (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  has_ty phi Gamma (unglue_contr a T f B v y)
    (TPath (ty_dshift (hfiber (TGlue a T f B) B (unglue_fun a f) v)) (unglue_centre a f B v) y).
Proof.
  intros HG Hv Hy; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (has_ty_unglue_centre _ _ _ _ _ _ _ HG Hv) as Hc.
  pose proof (hfiber_wf _ _ _ _ _ _ HG HB (has_ty_unglue_fun _ _ _ _ _ _ HG) Hv) as HF.
  set (F := hfiber (TGlue a T f B) B (unglue_fun a f) v) in *.
  pose proof (wf_ty_dshift _ _ _ HF) as HF'.
  pose proof (has_ty_dshift _ _ _ _ Hc) as Hc'; pose proof (has_ty_dshift _ _ _ _ Hy) as Hy'.
  assert (HG' : wf_ty (cshift_ctx phi) (dshift_ctx Gamma)
    (TGlue (cshift a) (ty_dshift T) (tm_dshift f) (ty_dshift B))) by exact (wf_ty_dshift _ _ _ HG).
  pose proof (has_ty_dshift _ _ _ _ Hv) as Hv'.
  set (p := cshift_ctx phi) in *; set (G := dshift_ctx Gamma) in *.
  set (c0 := UaTyping.ua_c0) in *; set (c1 := UaTyping.ua_c1) in *.
  assert (Hx : has_ty (cor c0 c1 :: p) G (tsplit c0 (tm_dshift (unglue_centre a f B v)) c1 (tm_dshift y))
    (ty_dshift F)).
  { apply Typing.T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HF' | inc_cof] |
      eapply has_ty_incl; [exact Hc' | inc_cof] | eapply has_ty_incl; [exact Hy' | inc_cof] |].
    apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply UaTyping.ua_bot.
    all: eapply has_ty_incl; [eassumption | inc_cof]. }
  unfold F in Hx, HF'; rewrite unglue_fiber_dshift in Hx, HF'.
  destruct (fib_extend_typed _ _ _ _ _ _ _ _ _ HG' Hv' Hx) as [Hb Eb].
  rewrite <- unglue_fiber_dshift in Hb, Eb, Hx; fold F in Hb, Eb, Hx.
  set (x := tsplit c0 (tm_dshift (unglue_centre a f B v)) c1 (tm_dshift y)) in *.
  set (b := fib_extend _ _ _ _ _ _ x) in *.
  assert (Hend : forall r, entails phi (cor (ceq r d0) (ceq r d1)) ->
    has_ty phi Gamma (tsplit (ceq r d0) (unglue_centre a f B v) (ceq r d1) y) F /\
    tm_eq phi Gamma (tm_dsubst1 r b) (tsplit (ceq r d0) (unglue_centre a f B v) (ceq r d1) y) F).
  { intros r Hr.
    pose proof (proj1 (proj2 (proj2 DimStability.judg_dsubst)) _ _ _ _ Hx (dscons r dvar)) as Hx0.
    pose proof (proj2 (proj2 (proj2 (proj2 DimStability.judg_dsubst))) _ _ _ _ _ Eb (dscons r dvar)) as Eb0.
    unfold p, G in Hx0, Eb0; cbn [List.map] in Hx0, Eb0; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in Hx0, Eb0.
    assert (Ex : Syntax.tm_dsubst (dscons r dvar) x = tsplit (ceq r d0) (unglue_centre a f B v) (ceq r d1) y).
    { unfold x, c0, c1, UaTyping.ua_c0, UaTyping.ua_c1, tsplit.
      cbn [Syntax.tm_dsubst Syntax.csubst Syntax.dsubst dscons].
      now rewrite !UaTyping.ua_dsubst1_shift. }
    assert (Ec : Syntax.csubst (dscons r dvar) (cor c0 c1) = cor (ceq r d0) (ceq r d1)) by reflexivity.
    change (Syntax.ty_dsubst (dscons r dvar) (ty_dshift F)) with (ty_dsubst1 r (ty_dshift F)) in Hx0, Eb0.
    change (Syntax.tm_dsubst (dscons r dvar) b) with (tm_dsubst1 r b) in Eb0.
    rewrite ty_dsubst1_shift, Ex, Ec in Hx0, Eb0.
    split; [exact (has_ty_cof_le _ _ _ _ Hx0 _ (cof_le_cut _ _ Hr)) |].
    exact (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Eb0 (cof_le_cut _ _ Hr)). }
  assert (H0 : entails phi (cor (ceq d0 d0) (ceq d0 d1))).
  { apply (CartesianInterval_Conj.Stability.entails_le nil); [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
    apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? []. }
  assert (H1 : entails phi (cor (ceq d1 d0) (ceq d1 d1))).
  { apply (CartesianInterval_Conj.Stability.entails_le nil); [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
    apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? []. }
  change (has_ty phi Gamma (plam b) (TPath (ty_dshift F) (unglue_centre a f B v) y)).
  apply Typing.T_plam; [exact (wf_ty_dshift _ _ _ HF) | exact Hb | |]; rewrite ty_dsubst1_shift.
  - destruct (Hend d0 H0) as [Hs E].
    apply (E_trans _ _ _ _ _ _ E), E_split_l; [exact Hs | apply CartesianInterval_Conj.Entailment.E_refl].
  - destruct (Hend d1 H1) as [Hs E].
    apply (E_trans _ _ _ _ _ _ E), E_split_r; [exact Hs | apply CartesianInterval_Conj.Entailment.E_refl].
Qed.



(** ** [unglue] is an equivalence *)

(** The proof of [is_equiv] for [unglue_fun] from a contraction [c] of
    its fiber: at [v : B], [unglue_centre] and, to each [y] of the
    fiber, [c] at [v] and [y]. UaContrExt.v's contraction gives
    another ([UaUnglueEquivExt.v]). *)
Definition unglue_is_equiv_with (c : cof -> ty -> tm -> ty -> tm -> tm -> tm)
    (a : cof) (T : ty) (f : tm) (B : ty) : tm :=
  lam (pair (unglue_centre a (tm_ren S f) (ty_ren S B) (var 0))
    (lam (c a (ty_ren S (ty_ren S T)) (tm_ren S (tm_ren S f)) (ty_ren S (ty_ren S B))
       (var 1) (var 0)))).

Lemma unglue_is_equiv_with_typed (c : cof -> ty -> tm -> ty -> tm -> tm -> tm) :
  (forall phi Gamma a T f B v y,
    wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
    has_ty phi Gamma y (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
    has_ty phi Gamma (c a T f B v y)
      (TPath (ty_dshift (hfiber (TGlue a T f B) B (unglue_fun a f) v)) (unglue_centre a f B v) y)) ->
  forall phi Gamma a T f B,
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma (unglue_is_equiv_with c a T f B) (is_equiv (TGlue a T f B) B (unglue_fun a f)).
Proof.
  intros Hcontr phi Gamma a T f B HG; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HB) | exact HB]).
  assert (HG1 : wf_ty phi (B :: Gamma) (TGlue a (ty_ren S T) (tm_ren S f) (ty_ren S B)))
    by exact (wf_ty_weaken _ _ _ _ HG HC1).
  assert (Hv1 : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (hfiber_wf _ _ _ _ _ _ HG1 (wf_ty_weaken _ _ _ _ HB HC1) (has_ty_unglue_fun _ _ _ _ _ _ HG1) Hv1) as HX.
  set (X := hfiber (TGlue a (ty_ren S T) (tm_ren S f) (ty_ren S B)) (ty_ren S B) (unglue_fun a (tm_ren S f)) (var 0)) in *.
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HX) as HCX.
  unfold is_equiv, IdentityEquiv.is_equiv; rewrite unglue_fun_ren.
  change (has_ty phi Gamma (unglue_is_equiv_with c a T f B) (TPi B (contractible X))).
  pose proof (has_ty_unglue_centre _ _ _ _ _ _ _ HG1 Hv1) as Hc; fold X in Hc.
  assert (HC2 : wf_ctx phi (X :: B :: Gamma)) by (apply Typing.C_cons; [exact HC1 | exact HX]).
  assert (HG2 : wf_ty phi (X :: B :: Gamma)
    (TGlue a (ty_ren S (ty_ren S T)) (tm_ren S (tm_ren S f)) (ty_ren S (ty_ren S B))))
    by exact (wf_ty_weaken _ _ _ _ HG1 HC2).
  assert (Hv2 : has_ty phi (X :: B :: Gamma) (var 1) (ty_ren S (ty_ren S B)))
    by (apply Typing.T_var; [exact HC2 | do 2 constructor]).
  assert (Hy2 : has_ty phi (X :: B :: Gamma) (var 0)
    (hfiber (TGlue a (ty_ren S (ty_ren S T)) (tm_ren S (tm_ren S f)) (ty_ren S (ty_ren S B)))
      (ty_ren S (ty_ren S B)) (unglue_fun a (tm_ren S (tm_ren S f))) (var 1))).
  { rewrite <- unglue_fun_ren.
    assert (EX : ty_ren S X = hfiber (TGlue a (ty_ren S (ty_ren S T)) (tm_ren S (tm_ren S f)) (ty_ren S (ty_ren S B)))
      (ty_ren S (ty_ren S B)) (tm_ren S (unglue_fun a (tm_ren S f))) (var 1))
      by (unfold X; apply ComGlueLaws.ty_ren_hfiber).
    rewrite <- EX; apply Typing.T_var; [exact HC2 | constructor]. }
  pose proof (Hcontr _ _ _ _ _ _ _ _ HG2 Hv2 Hy2) as Hl.
  assert (EX : ty_ren S X = hfiber (TGlue a (ty_ren S (ty_ren S T)) (tm_ren S (tm_ren S f)) (ty_ren S (ty_ren S B)))
    (ty_ren S (ty_ren S B)) (unglue_fun a (tm_ren S (tm_ren S f))) (var 1)).
  { rewrite <- unglue_fun_ren; unfold X; apply ComGlueLaws.ty_ren_hfiber. }
  rewrite <- EX in Hl.
  try rewrite contractible_def in HCX |- *; unfold contractible in HCX |- *.
  destruct (wf_sigma_inv _ _ _ _ HCX) as [_ HP].
  unfold unglue_is_equiv_with; apply Typing.T_lam; [exact HB | exact HCX |].
  apply Typing.T_pair; [exact HX | exact HP | exact Hc |].
  rewrite <- contr_snd_ty, unglue_centre_ren.
  apply Typing.T_lam; [exact HX | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hl) | exact Hl].
Qed.

Definition unglue_is_equiv (a : cof) (T : ty) (f : tm) (B : ty) : tm :=
  unglue_is_equiv_with unglue_contr a T f B.

Lemma unglue_is_equiv_typed phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma (unglue_is_equiv a T f B) (is_equiv (TGlue a T f B) B (unglue_fun a f)).
Proof. exact (unglue_is_equiv_with_typed unglue_contr unglue_contr_typed phi Gamma a T f B). Qed.

(** [unglue] paired with that proof: an equivalence from the Glue type to its base. *)
Definition unglue_equiv (a : cof) (T : ty) (f : tm) (B : ty) : tm :=
  pair (unglue_fun a f) (unglue_is_equiv a T f B).

Theorem unglue_equiv_typed phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma (unglue_equiv a T f B) (equiv (TGlue a T f B) B).
Proof.
  intros HG; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & _ & _).
  apply IsEquivTyping.pair_equiv_typed;
    [exact HG | exact HB | exact (has_ty_unglue_fun _ _ _ _ _ _ HG) | exact (unglue_is_equiv_typed _ _ _ _ _ _ HG)].
Qed.
