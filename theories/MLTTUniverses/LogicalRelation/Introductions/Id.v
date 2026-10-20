(** Reducible identity types of D3: the type and its code, and
    reflexivity.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Id.v at commit 9ca549d, its
    IdRed, IdCongRedU and reflCongRed0.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Escape, .Symmetry, .Transitivity,
    .Reduction, .Conversion, .Irrelevance, .Inversion,
    MLTTUniverses.LogicalRelation.Introductions.Universe.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Conversion Irrelevance Inversion.
From Loquat.MLTTUniverses.LogicalRelation.Introductions Require Import
  Universe.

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
    intros hj haa' hxx' hyy'.
    pose proof (RedTmEq_U_El haa') as hEl.
    destruct (escape_RedTmEq haa') as [[tya tya' caa']].
    destruct (escape_RedTyEq hEl) as [[_ _ cEl]].
    destruct (escape_RedTmEq hxx') as [[tyx tyx' cxx']].
    destruct (escape_RedTmEq hyy') as [[tyy tyy' cyy']].
    assert (tyx'' : [Γ |- x' : tEl a']) by (eapply ty_conv; eassumption).
    assert (tyy'' : [Γ |- y' : tEl a']) by (eapply ty_conv; eassumption).
    pose proof (redtmwf_refl (ty_cId tya tyx tyy)) as r.
    pose proof (redtmwf_refl (ty_cId tya' tyx'' tyy'')) as r'.
    unshelve eapply (RedTmEq_U_intro
      {| URedTm_te := cId a x y; URedTm_red := r; URedTm_code := IdCode |}
      {| URedTm_te := cId a' x' y'; URedTm_red := r'; URedTm_code := IdCode |}
      hj).
    - apply convtm_cId; assumption.
    - eapply RedTyEq_redSubst; [exact (RedTyEq_Id hEl hxx' hyy')| |];
        apply (redty_elId (l := j)); assumption.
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
    exists (tRefl A0 z) (tRefl A1 z'); unfold IdRedTy_outTy; cbn.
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
    intros hA hxx'.
    pose proof (RedTmEq_refl_l hxx') as hx.
    destruct (escape_RedTyEq hA) as [[wfA wfA' cA]].
    apply RedTmEq_refl_gen; try assumption.
    - exact (RedTyEq_Id (RedTyEq_refl_l hA) hx hx).
    - etransitivity; [exact cA|symmetry; exact cA].
  Qed.

End Id.
