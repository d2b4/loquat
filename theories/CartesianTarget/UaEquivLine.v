(** Part (u4b2) of docs/plans/d4-d5-cons.md, in C5: the line of
    equivalences from the identity to [e] at a fresh dimension [i],
    over UaFunLine.v's line of functions [ua_fun]. Its proof that
    [ua_fun] is an equivalence ([ua_is_equiv], [ua_is_equiv_typed]) is
    the coercion from [i = 0] of the identity's
    ([ua_is_equiv_coe_typed]), corrected at [(i = 0) ∨ (i = 1)] to the
    identity's and [e]'s by UaContrProp.v's [is_equiv_ext]; the pair
    ([ua_equiv], [ua_equiv_typed]) is the identity equivalence where
    [i = 0] ([ua_equiv_end0]) and [e] where [i = 1] ([ua_equiv_end1]).

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §5.1 (p. 12), the extension
    [contr p [φ ↦ u]] of a partial proof of contractibility, applied to
    a proof of [isEquiv] transported along the line, and Example 8
    (p. 14). Difference: the proof at a general [i] is a coercion from
    [i = 0], corrected on both ends, since C5's Glue type takes one
    cofibration and no equivalence is given at [i].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping.
From Loquat.CartesianTarget Require RowWeakGlueTyping UaFunLine UaContrProp.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

Local Notation c0 := UaTyping.ua_c0.
Local Notation c1 := UaTyping.ua_c1.

(** * The type of proofs that [ua_fun] is an equivalence *)

Definition ua_is_equiv_ty (b X e : tm) : ty :=
  is_equiv (TEl b) (UaFunLine.ua_glue_ty b X e) (UaFunLine.ua_fun e).

Lemma ua_is_equiv_ty_wf psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  wf_ty psi G (ua_is_equiv_ty b X e).
Proof.
  intros Hb HX He; pose proof (UaFunLine.ua_fun_typed _ _ _ _ _ _ Hb HX He) as Hf.
  apply IsEquivTyping.is_equiv_wf; [apply (Typing.W_El _ _ l), Hb | exact (UaFunLine.ua_glue_ty_wf _ _ _ _ _ _ Hb HX He) | exact Hf].
Qed.

(** Where [i = 0], the type of the identity's proofs. *)
Lemma ua_is_equiv_ty_end0 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  ty_eq (c0 :: psi) G (ua_is_equiv_ty b X e) (is_equiv (TEl b) (TEl b) id_fun).
Proof.
  intros Hb HX He; pose proof (UaFunLine.ua_glue_ty_wf _ _ _ _ _ _ Hb HX He) as Hw.
  assert (HB : wf_ty (c0 :: psi) G (TEl b)) by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hb | inc_cof]).
  apply TE_sym, IsEquivTyping.is_equiv_eq; [exact HB | exact HB | exact HB | eapply wf_ty_incl; [exact Hw | inc_cof] |
    apply Typing.TE_refl, HB | apply TE_sym, (UaFunLine.ua_glue_ty_end0 _ _ _ _ _ _ Hb HX He) | apply id_fun_typed, HB |].
  apply E_sym, (UaFunLine.ua_fun_end0 _ _ _ _ _ _ Hb HX He).
Qed.

(** Where [i = 1], the type of proofs that [e]'s function is one. *)
Lemma ua_is_equiv_ty_end1 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  ty_eq (c1 :: psi) G (ua_is_equiv_ty b X e) (is_equiv (TEl b) (TEl X) (equiv_fun e)).
Proof.
  intros Hb HX He; pose proof (UaFunLine.ua_glue_ty_wf _ _ _ _ _ _ Hb HX He) as Hw.
  assert (HB : wf_ty (c1 :: psi) G (TEl b)) by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hb | inc_cof]).
  assert (HX1 : wf_ty (c1 :: psi) G (TEl X)) by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact HX | inc_cof]).
  apply TE_sym, IsEquivTyping.is_equiv_eq; [exact HB | exact HX1 | exact HB | eapply wf_ty_incl; [exact Hw | inc_cof] |
    apply Typing.TE_refl, HB | apply TE_sym, (UaFunLine.ua_glue_ty_end1 _ _ _ _ _ _ Hb HX He) | |].
  - apply FiberTyping.has_ty_equiv_fun; eapply has_ty_incl; [exact He | inc_cof].
  - apply E_sym, (UaFunLine.ua_fun_end1 _ _ _ _ _ _ Hb HX He).
Qed.

(** * The coercion from [i = 0] *)

(** The type above at a fresh dimension [j], [i] weakened past it, is a
    line whose instance at [i] is the type itself. *)
Lemma ua_is_equiv_ty_line b X e :
  ty_dsubst1 (dvar 0) (ua_is_equiv_ty (tm_dshift b) (tm_dshift X) (tm_dshift e)) = ua_is_equiv_ty b X e.
Proof.
  unfold ua_is_equiv_ty, ty_dsubst1, is_equiv, tm_dshift, ty_dsubst, tm_dsubst, Syntax.ty_dsubst1.
  rewrite Loquat.CartesianTarget.IdentityEquiv.ty_dsubst_is_equiv.
  unfold UaFunLine.ua_glue_ty, UaFunLine.ua_fun, UaFunLine.ua_glue, TEl, TGlue, cor, tsplit, lam, glue, app,
    equiv_fun, var, UaTyping.ua_c0, UaTyping.ua_c1, Equivalences.equiv_fun, ceq, dvar, d0, d1, tm_dshift.
  cbn [Syntax.ty_dsubst Syntax.tm_dsubst Syntax.csubst Syntax.dsubst Syntax.dscons].
  rewrite Loquat.CartesianTarget.IdentityEquiv.tm_dsubst_id_equiv; cbn [Syntax.ty_dsubst].
  rewrite !tm_dsubst_ren, !UaTyping.ua_dsubst1_shift; reflexivity.
Qed.

(** The identity's proof coerced along that line from [j = 0] to [i]. *)
Definition ua_is_equiv_coe (b X e : tm) : tm :=
  coe (ua_is_equiv_ty (tm_dshift b) (tm_dshift X) (tm_dshift e)) d0 (dvar 0) (id_is_equiv (TEl b)).

Lemma ua_is_equiv_coe_typed psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi G (ua_is_equiv_coe b X e) (ua_is_equiv_ty b X e).
Proof.
  intros Hb HX He.
  pose proof (has_ty_dshift _ _ _ _ Hb) as Hb'; pose proof (has_ty_dshift _ _ _ _ HX) as HX'.
  pose proof (has_ty_dshift _ _ _ _ He) as He'.
  unfold Syntax.ty_dshift in Hb', HX', He'; rewrite ComGlueLaws.ty_dsubst_equiv in He'.
  change (Syntax.ty_dsubst Syntax.dshift (TU l)) with (TU l) in Hb', HX'.
  change (has_ty (cshift_ctx psi) (dshift_ctx G) (tm_dshift e) (equiv (TEl (tm_dshift b)) (TEl (tm_dshift X)))) in He'.
  pose proof (ua_is_equiv_ty_wf _ _ _ _ _ _ Hb' HX' He') as HL.
  (* The identity's proof, typed in the line where [j = 0], then at [j := 0]. *)
  assert (H0 : has_ty (c0 :: cshift_ctx psi) (dshift_ctx G) (id_is_equiv (TEl (tm_dshift b)))
    (ua_is_equiv_ty (tm_dshift b) (tm_dshift X) (tm_dshift e))).
  { assert (HB0 : wf_ty (c0 :: cshift_ctx psi) (dshift_ctx G) (TEl (tm_dshift b)))
      by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hb' | inc_cof]).
    apply (Typing.T_conv _ _ _ _ _ (id_is_equiv_typed _ _ _ HB0)).
    apply TE_sym, (ua_is_equiv_ty_end0 _ _ _ _ _ _ Hb' HX' He'). }
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H0 (dscons d0 dvar)) as H1.
  cbn [List.map] in H1; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H1.
  apply (fun H => UaTyping.ua_has_ty_le _ _ _ _ _ H
    (CartesianInterval_Conj.Stability.cof_le_cut _ _ (CartesianInterval_Conj.Entailment.E_refl _ _))) in H1.
  rewrite IdentityEquiv.tm_dsubst_id_is_equiv in H1.
  change (Syntax.ty_dsubst (dscons d0 dvar) (TEl (tm_dshift b))) with (TEl (tm_dsubst (dscons d0 dvar) (tm_dshift b))) in H1.
  rewrite UaTyping.ua_dsubst1_shift in H1.
  rewrite <- ua_is_equiv_ty_line; exact (FillTyping.has_ty_coe _ _ _ _ _ _ HL H1).
Qed.

(** * The proof corrected at [(i = 0) ∨ (i = 1)] *)

(** [e]'s second component proves that its function is an equivalence. *)
Lemma has_ty_equiv_snd psi G T B e :
  has_ty psi G e (equiv T B) -> has_ty psi G (snd e) (is_equiv T B (equiv_fun e)).
Proof.
  intros He; rewrite IdentityEquiv.equiv_is_equiv in He.
  pose proof (Typing.T_snd _ _ _ _ _ He) as H; rewrite IdentitySquare.is_equiv_subst1 in H; exact H.
Qed.

(** The identity's proof where [i = 0] and [e]'s where [i = 1]. *)
Definition ua_is_equiv_split (b e : tm) : tm := tsplit c0 (id_is_equiv (TEl b)) c1 (snd e).

Lemma ua_is_equiv_split_typed psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty (cor c0 c1 :: psi) G (ua_is_equiv_split b e) (ua_is_equiv_ty b X e).
Proof.
  intros Hb HX He; pose proof (has_ty_equiv_snd _ _ _ _ _ He) as Hs.
  assert (Hi : List.incl psi (cor c0 c1 :: psi)) by inc_cof.
  pose proof (has_ty_incl _ _ _ _ _ Hb Hi) as Hb'; pose proof (has_ty_incl _ _ _ _ _ HX Hi) as HX'.
  pose proof (has_ty_incl _ _ _ _ _ He Hi) as He'.
  assert (HB : wf_ty (c0 :: cor c0 c1 :: psi) G (TEl b))
    by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hb | inc_cof]).
  assert (H0 : has_ty (c0 :: cor c0 c1 :: psi) G (id_is_equiv (TEl b)) (ua_is_equiv_ty b X e)).
  { apply (Typing.T_conv _ _ _ _ _ (id_is_equiv_typed _ _ _ HB)).
    apply TE_sym, (ua_is_equiv_ty_end0 _ _ _ _ _ _ Hb' HX' He'). }
  assert (H1 : has_ty (c1 :: cor c0 c1 :: psi) G (snd e) (ua_is_equiv_ty b X e)).
  { apply (Typing.T_conv _ _ _ (is_equiv (TEl b) (TEl X) (equiv_fun e))); [eapply has_ty_incl; [exact Hs | inc_cof] |].
    apply TE_sym, (ua_is_equiv_ty_end1 _ _ _ _ _ _ Hb' HX' He'). }
  apply Typing.T_split; [apply E_hyp; now left | | exact H0 | exact H1 |].
  - eapply wf_ty_incl; [exact (ua_is_equiv_ty_wf _ _ _ _ _ _ Hb HX He) | inc_cof].
  - apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply UaTyping.ua_bot.
    + eapply has_ty_incl; [exact H0 | inc_cof].
    + eapply has_ty_incl; [exact H1 | inc_cof].
Qed.

Definition ua_is_equiv (b X e : tm) : tm :=
  UaContrProp.is_equiv_ext (TEl b) (UaFunLine.ua_glue_ty b X e) (UaFunLine.ua_fun e)
    (ua_is_equiv_coe b X e) (cor c0 c1) (ua_is_equiv_split b e).

Theorem ua_is_equiv_typed psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi G (ua_is_equiv b X e) (ua_is_equiv_ty b X e).
Proof.
  intros Hb HX He.
  exact (proj1 (UaContrProp.is_equiv_ext_typed _ _ _ _ _ _ _ _ (ua_is_equiv_coe_typed _ _ _ _ _ _ Hb HX He)
    (ua_is_equiv_split_typed _ _ _ _ _ _ Hb HX He))).
Qed.

Theorem ua_is_equiv_end0 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  tm_eq (c0 :: psi) G (ua_is_equiv b X e) (id_is_equiv (TEl b)) (is_equiv (TEl b) (TEl b) id_fun).
Proof.
  intros Hb HX He.
  pose proof (proj2 (UaContrProp.is_equiv_ext_typed _ _ _ _ _ _ _ _ (ua_is_equiv_coe_typed _ _ _ _ _ _ Hb HX He)
    (ua_is_equiv_split_typed _ _ _ _ _ _ Hb HX He))) as E.
  assert (Hle : CartesianInterval_Conj.Stability.cof_le (c0 :: psi) (cor c0 c1 :: psi)).
  { apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof |].
    apply CartesianInterval_Conj.Entailment.E_or_l, E_hyp, List.in_eq. }
  apply (fun H => Typing.E_conv _ _ _ _ _ _ H (ua_is_equiv_ty_end0 _ _ _ _ _ _ Hb HX He)).
  apply (E_trans _ _ _ _ _ _ (KanSystems.tm_eq_cof_le _ _ _ _ _ _ E Hle)), E_split_l; [| apply E_hyp, List.in_eq].
  exact (has_ty_cof_le _ _ _ _ (ua_is_equiv_split_typed _ _ _ _ _ _ Hb HX He) _ Hle).
Qed.

Theorem ua_is_equiv_end1 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  tm_eq (c1 :: psi) G (ua_is_equiv b X e) (snd e) (is_equiv (TEl b) (TEl X) (equiv_fun e)).
Proof.
  intros Hb HX He.
  pose proof (proj2 (UaContrProp.is_equiv_ext_typed _ _ _ _ _ _ _ _ (ua_is_equiv_coe_typed _ _ _ _ _ _ Hb HX He)
    (ua_is_equiv_split_typed _ _ _ _ _ _ Hb HX He))) as E.
  assert (Hle : CartesianInterval_Conj.Stability.cof_le (c1 :: psi) (cor c0 c1 :: psi)).
  { apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof |].
    apply CartesianInterval_Conj.Entailment.E_or_r, E_hyp, List.in_eq. }
  apply (fun H => Typing.E_conv _ _ _ _ _ _ H (ua_is_equiv_ty_end1 _ _ _ _ _ _ Hb HX He)).
  apply (E_trans _ _ _ _ _ _ (KanSystems.tm_eq_cof_le _ _ _ _ _ _ E Hle)), E_split_r; [| apply E_hyp, List.in_eq].
  exact (has_ty_cof_le _ _ _ _ (ua_is_equiv_split_typed _ _ _ _ _ _ Hb HX He) _ Hle).
Qed.

(** * The line of equivalences *)

Definition ua_equiv (b X e : tm) : tm := pair (UaFunLine.ua_fun e) (ua_is_equiv b X e).

Theorem ua_equiv_typed psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi G (ua_equiv b X e) (equiv (TEl b) (UaFunLine.ua_glue_ty b X e)).
Proof.
  intros Hb HX He; pose proof (Typing.W_El _ _ _ _ Hb) as HB.
  apply IsEquivTyping.pair_equiv_typed; [exact HB | exact (UaFunLine.ua_glue_ty_wf _ _ _ _ _ _ Hb HX He) |
    exact (UaFunLine.ua_fun_typed _ _ _ _ _ _ Hb HX He) | exact (ua_is_equiv_typed _ _ _ _ _ _ Hb HX He)].
Qed.

(** Where [i = 0], the identity equivalence. *)
Theorem ua_equiv_end0 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  tm_eq (c0 :: psi) G (ua_equiv b X e) (id_equiv (TEl b)) (equiv (TEl b) (TEl b)).
Proof.
  intros Hb HX He.
  assert (HB : wf_ty (c0 :: psi) G (TEl b)) by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hb | inc_cof]).
  pose proof (UaFunLine.ua_fun_end0 _ _ _ _ _ _ Hb HX He) as Ef.
  pose proof (Presupposition.has_ty_wf_ty _ _ _ _ (id_fun_typed _ _ _ HB)) as HP.
  unfold ua_equiv, id_equiv, IdentityEquiv.id_equiv; rewrite IdentityEquiv.equiv_is_equiv.
  apply Typing.E_pair; [exact HP | apply IsEquivTyping.is_equiv_fam_wf; exact HB | exact Ef |].
  rewrite IdentitySquare.is_equiv_subst1.
  apply (Typing.E_conv _ _ _ _ _ _ (ua_is_equiv_end0 _ _ _ _ _ _ Hb HX He)).
  apply IsEquivTyping.is_equiv_eq_fun; [exact HB | exact HB | apply id_fun_typed, HB | apply E_sym, Ef].
Qed.

(** Where [i = 1], [e]. *)
Theorem ua_equiv_end1 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  tm_eq (c1 :: psi) G (ua_equiv b X e) e (equiv (TEl b) (TEl X)).
Proof.
  intros Hb HX He.
  assert (He1 : has_ty (c1 :: psi) G e (equiv (TEl b) (TEl X))) by (eapply has_ty_incl; [exact He | inc_cof]).
  assert (HB : wf_ty (c1 :: psi) G (TEl b)) by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hb | inc_cof]).
  assert (HX1 : wf_ty (c1 :: psi) G (TEl X)) by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact HX | inc_cof]).
  pose proof (UaFunLine.ua_fun_end1 _ _ _ _ _ _ Hb HX He) as Ef.
  pose proof (FiberTyping.has_ty_equiv_fun _ _ _ _ _ He1) as Hf.
  unfold ua_equiv; rewrite IdentityEquiv.equiv_is_equiv in He1 |- *.
  apply (E_trans _ _ _ (pair (fst e) (snd e))); [| apply E_sym, Typing.E_pair_eta, He1].
  apply Typing.E_pair; [exact (Presupposition.has_ty_wf_ty _ _ _ _ Hf) | apply IsEquivTyping.is_equiv_fam_wf; [exact HB | exact HX1] |
    exact Ef |].
  rewrite IdentitySquare.is_equiv_subst1.
  apply (Typing.E_conv _ _ _ _ _ _ (ua_is_equiv_end1 _ _ _ _ _ _ Hb HX He)).
  apply IsEquivTyping.is_equiv_eq_fun; [exact HB | exact HX1 | exact Hf | apply E_sym, Ef].
Qed.
