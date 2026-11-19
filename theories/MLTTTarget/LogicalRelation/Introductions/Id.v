(** Reducible identity types of D5: the type and its code, and
    reflexivity. The code and reflexivity are instances of LibLogRel's
    LogRelIntroIdProp.v. Then the eliminator: J applied to reducible
    arguments, LibLogRel's LogRelIntroIdElimProp.v at this relation
    ([RedTmEq_IdElim]).

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Id.v at commit 9ca549d, its
    IdRed, IdCongRedU and reflCongRed0; then its idElimPropCongRed and
    idElimCongRed.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Id,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Conversion Irrelevance Inversion Neutral.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe.
From Loquat.LibLogRel Require LogRelIntroIdProp LogRelIntroIdElimProp.

Section Id.
  Context `{GenericTypingProperties}.

  (** The term relation of the carrier, as reducible equality. *)
  Definition IdRel l Γ A : term -> term -> Prop :=
    fun t u => [Γ ||-<l> t ≅ u : A].

  Lemma IdRel_PER {l Γ A} : RelationClasses.PER (IdRel l Γ A).
  Proof.
    split; [intros ?? h; exact (RedTmEq_sym h)
      |intros ??? h h'; exact (RedTmEq_trans h h')].
  Qed.

  (** ** The type *)

  Theorem RedTyEq_Id {l Γ A A' t t' u u'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> t ≅ t' : A] -> [Γ ||-<l> u ≅ u' : A] ->
    [Γ ||-<l> tId A t u ≅ tId A' t' u'].
  Proof.
    intros hA htt' huu'.
    destruct (escape_RedTyEq hA) as [[wfA wfA' cA]].
    destruct (escape_RedTmEq htt') as [[tyt tyt' ct]].
    destruct (escape_RedTmEq huu') as [[tyu tyu' cu]].
    unshelve epose (IA := Build_IdRedTy Γ (tId A t u) (tId A' t' u')
      A A' t t' u u' _ _ _).
    1: apply redtywf_refl, wft_Id; assumption.
    1: apply redtywf_refl, wft_Id; [assumption|eapply ty_conv; eassumption..].
    1: apply convty_Id; assumption.
    exists (IdRedTmEq IA (IdRel l Γ A)).
    unfold LogRel; eapply (LRId _ _ IA (IdRel l Γ A)); cbn;
      [|exact IdRel_PER|exact htt'|exact huu'|apply RelEquiv_refl].
    exact (RedTyEq_LogRel hA).
  Qed.

  (** Reducible equality at an identity type is that of its cases, at
      the carrier's reducible equality. *)
  Lemma RedTmEq_Id_inv {l Γ A t u e e' X Y} (IA : IdRedTy Γ X Y) :
    IdRedTy_tyL IA = A -> IdRedTy_lhsL IA = t -> IdRedTy_rhsL IA = u ->
    [Γ ||-<l> e ≅ e' : tId A t u] -> IdRedTmEq IA (IdRel l Γ A) e e'.
  Proof.
    intros eT ex ey [R [h he]].
    destruct (LogRel_Id_inv h)
      as [IA' [RT [eT' [ex' [ey' [hT [_ [_ [_ hE]]]]]]]]].
    eapply (IdRedTmEq_irrel_impl IA' IA RT); [congruence..| |].
    - exact (LogRel_RedTmEq hT).
    - exact (proj1 (hE e e') he).
  Qed.

  Lemma RedTmEq_Id_intro {l Γ A t u e e' X Y} (IA : IdRedTy Γ X Y) :
    IdRedTy_tyL IA = A -> IdRedTy_lhsL IA = t -> IdRedTy_rhsL IA = u ->
    [Γ ||-<l> tId A t u] -> IdRedTmEq IA (IdRel l Γ A) e e' ->
    [Γ ||-<l> e ≅ e' : tId A t u].
  Proof.
    intros eT ex ey [R h] he; exists R; split; [exact h|].
    destruct (LogRel_Id_inv h)
      as [IA' [RT [eT' [ex' [ey' [hT [_ [_ [_ hE]]]]]]]]].
    apply (proj2 (hE e e')).
    eapply (IdRedTmEq_irrel_impl IA IA' (IdRel l Γ A)); [congruence..| |].
    - exact (RelEquiv_sym _ _ (LogRel_RedTmEq hT)).
    - exact he.
  Qed.

  (** ** The code *)

  Theorem RedTmEq_cId {l Γ j a a' x x' y y'} :
    j < l -> [Γ ||-<l> a ≅ a' : U j] ->
    [Γ ||-<j> x ≅ x' : tEl a] -> [Γ ||-<j> y ≅ y' : tEl a] ->
    [Γ ||-<l> cId a x y ≅ cId a' x' y' : U j].
  Proof.
    exact (LogRelIntroIdProp.RedTmEq_cId_prop
      (U := fun k => U k) (isCode := isCode) (El := tEl) (cId := cId) RedTyEq RedTmEq
      (fun _ _ _ _ _ n m h => RedTmEq_U_El_lifts n m h)
      (fun _ _ _ _ _ n h => RedTmEq_U_conv_lifts n h)
      (fun _ _ _ _ _ cL cR TL TR => RedTmEq_U_intro_red cL cR TL TR)
      (fun _ _ _ _ _ _ _ _ hA ht hu => RedTyEq_Id hA ht hu)
      (fun _ _ _ n h => ty_lifts n h) (fun _ _ _ c => redtmwf_lifts c)
      (fun _ _ _ => IdCode) (fun _ _ _ _ _ => ty_cId) (fun _ _ _ _ _ _ _ _ => convtm_cId)
      (fun _ _ _ _ _ => redty_elId) (fun _ _ _ _ _ => redtm_liftId)).
  Qed.

  (** ** Reflexivity *)

  (** Two reflexivities at terms related to both endpoints are
      reducibly equal. *)
  Theorem RedTmEq_refl_gen {l Γ A x y A0 A1 z z'} :
    [Γ ||-<l> tId A x y] ->
    [Γ |- A0] -> [Γ |- A1] -> [Γ |- A ≅ A0] -> [Γ |- A ≅ A1] ->
    [Γ ||-<l> x ≅ z : A] -> [Γ ||-<l> x ≅ z' : A] ->
    [Γ ||-<l> y ≅ z : A] -> [Γ ||-<l> y ≅ z' : A] ->
    [Γ ||-<l> tRefl A0 z ≅ tRefl A1 z' : tId A x y].
  Proof.
    intros hId wfA0 wfA1 c0 c1 hxz hxz' hyz hyz'.
    destruct hId as [R h].
    destruct (LogRel_Id_inv h) as [IA [RT [eT [ex [ey _]]]]].
    apply (RedTmEq_Id_intro IA eT ex ey); [exists R; exact h|].
    destruct IA as [AL AR xL xR yL yR rL rR cI]; cbn in eT, ex, ey;
      subst AL xL yL.
    destruct (escape_RedTmEq hxz) as [[tyx tyz cxz]].
    destruct (escape_RedTmEq hxz') as [[_ tyz' cxz']].
    destruct (escape_RedTmEq hyz) as [[tyy _ cyz]].
    destruct (escape_RedTmEq hyz') as [[_ _ cyz']].
    assert (e0 : [Γ |- tId A0 z z ≅ tId A x y])
      by (symmetry; apply convty_Id; assumption).
    assert (e1 : [Γ |- tId A1 z' z' ≅ tId A x y])
      by (symmetry; apply convty_Id; assumption).
    assert (tyz0 : [Γ |- z : A0]) by (eapply ty_conv; eassumption).
    assert (tyz1 : [Γ |- z' : A1]) by (eapply ty_conv; eassumption).
    exists (tRefl A0 z) (tRefl A1 z'); cbn.
    - apply redtmwf_refl; eapply ty_conv; [apply ty_refl|]; eassumption.
    - apply redtmwf_refl; eapply ty_conv; [apply ty_refl|]; eassumption.
    - eapply convtm_conv; [apply convtm_refl|exact e0].
      + etransitivity; [symmetry|]; eassumption.
      + eapply convtm_conv; [|exact c0].
        etransitivity; [symmetry|]; eassumption.
    - eapply reflReq; cbn; eassumption.
  Qed.

  Theorem RedTmEq_refl {l Γ A A' x x'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> x ≅ x' : A] ->
    [Γ ||-<l> tRefl A x ≅ tRefl A' x' : tId A x x].
  Proof.
    exact (LogRelIntroIdProp.RedTmEq_refl_prop
      (U := fun k => U k) (isCode := isCode) (El := tEl) (cId := cId) RedTyEq RedTmEq
      (fun _ _ _ _ _ n m h => RedTmEq_U_El_lifts n m h)
      (fun _ _ _ _ _ n h => RedTmEq_U_conv_lifts n h)
      (fun _ _ _ _ _ cL cR TL TR => RedTmEq_U_intro_red cL cR TL TR)
      (fun _ _ _ _ _ _ _ _ hA ht hu => RedTyEq_Id hA ht hu)
      (fun _ _ _ n h => ty_lifts n h) (fun _ _ _ c => redtmwf_lifts c)
      (fun _ _ _ => IdCode) (fun _ _ _ _ _ => ty_cId) (fun _ _ _ _ _ _ _ _ => convtm_cId)
      (fun _ _ _ _ _ => redty_elId) (fun _ _ _ _ _ => redtm_liftId)
      (fun _ _ _ _ _ _ _ _ _ h w0 w1 c0 c1 h1 h2 h3 h4 =>
        RedTmEq_refl_gen h w0 w1 c0 c1 h1 h2 h3 h4)).
  Qed.

End Id.

Section IdElim.
  Context `{GenericTypingProperties}.

  (** The relation at an identity type, as [IdRedTmEq] at the
      endpoints' type's relation. *)
  Lemma RedTmEq_Id_inv_ex {l Γ A x y e e'} :
    [Γ ||-<l> e ≅ e' : tId A x y] ->
    exists IA : IdRedTy Γ (tId A x y) (tId A x y),
      IdRedTy_tyL IA = A /\ IdRedTy_lhsL IA = x /\ IdRedTy_rhsL IA = y /\
      IdRedTmEq IA (IdRel l Γ A) e e'.
  Proof.
    intros he; pose proof he as [R [h _]].
    destruct (LogRel_Id_inv h) as [IA [RT [eT [ex [ey _]]]]].
    exists IA; split; [exact eT|split; [exact ex|split; [exact ey|]]].
    exact (RedTmEq_Id_inv IA eT ex ey he).
  Qed.

  (** LibLogRel's eliminator at this relation. *)
  Theorem RedTmEq_IdElim {l Γ A A' x x' P P' hr hr' y y' e e'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
    [Γ ,, A' ,, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P'] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
    (forall z z' f f', [Γ ||-<l> z ≅ z' : A] ->
      [Γ ||-<l> f ≅ f' : tId A x z] ->
      [Γ ||-<l> P[f .: z..] ≅ P'[f' .: z'..]]) ->
    [Γ ||-<l> hr ≅ hr' : P[tRefl A x .: x..]] ->
    [Γ ||-<l> y ≅ y' : A] -> [Γ ||-<l> e ≅ e' : tId A x y] ->
    [Γ ||-<l> tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    exact (LogRelIntroIdElimProp.RedTmEq_IdElim_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ h e e' t t' c => RedTmEq_neu h e e' t t' c)
      (fun _ _ _ _ _ _ _ h => RedTmEq_Id_inv_ex h)
      (fun _ _ _ _ _ _ _ IA eT ex ey hT he => RedTmEq_Id_intro IA eT ex ey hT he)
      (fun _ _ _ _ _ _ _ _ hA ht hu => RedTyEq_Id hA ht hu)
      (fun _ _ _ _ _ _ _ _ _ h w0 w1 c0 c1 h1 h2 h3 h4 => RedTmEq_refl_gen h w0 w1 c0 c1 h1 h2 h3 h4)
      (fun _ _ _ _ _ _ hA hx => RedTmEq_refl hA hx)
      (fun _ _ _ _ _ _ => eq_refl)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => convneu_IdElim)
      (fun _ _ _ _ _ _ _ _ => redtm_idElimRefl)
      (fun _ _ _ _ _ _ _ _ => redtm_idElim)).
  Qed.

End IdElim.
