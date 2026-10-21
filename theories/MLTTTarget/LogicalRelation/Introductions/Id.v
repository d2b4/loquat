(** Reducible identity types of D5: the type and its code, and
    reflexivity.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Id.v at commit 9ca549d, its
    IdRed, IdCongRedU and reflCongRed0.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Id,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Symmetry, .Transitivity,
    .Reduction, .Conversion, .Irrelevance, .Inversion,
    MLTTTarget.LogicalRelation.Introductions.Universe.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Conversion Irrelevance Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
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
    destruct (escape_RedTmEq haa') as [[tya tya' _]].
    destruct (escape_RedTmEq hxx') as [[tyx tyx' cxx']].
    destruct (escape_RedTmEq hyy') as [[tyy tyy' cyy']].
    (* The decodings of the lifts are reducibly convertible to that of
       [a], so the endpoints are typed at them. *)
    assert (hL : forall n, [Γ ||-<j> tEl (lifts n a) ≅ tEl a]) by (intros n;
      exact (RedTyEq_trans (RedTmEq_U_El_lifts n 0 haa') (RedTyEq_sym hEl))).
    assert (hR : forall n, [Γ ||-<j> tEl (lifts n a') ≅ tEl a])
      by (intros n; exact (RedTyEq_sym (RedTmEq_U_El_lifts 0 n haa'))).
    assert (hty : forall b n z, [Γ ||-<j> tEl (lifts n b) ≅ tEl a] ->
      [Γ |- z : tEl a] -> inhabited ([Γ |- z : tEl (lifts n b)])).
    { intros b n z h hz; destruct (escape_RedTyEq h) as [[_ _ c]].
      constructor; eapply ty_conv; [exact hz|symmetry; exact c]. }
    assert (hred : forall b z w, [Γ |- b : U j] -> [Γ |- z : tEl a] ->
      [Γ |- w : tEl a] -> (forall n, [Γ ||-<j> tEl (lifts n b) ≅ tEl a]) ->
      forall n, inhabited
        ([Γ |- lifts n (cId b z w) :⤳*: cId (lifts n b) z w : U (n + j)])).
    { intros b z w tyb tyz tyw hb.
      apply (redtmwf_lifts (fun n => cId (lifts n b) z w)).
      - destruct (hty b 0 z (hb 0) tyz) as [hz],
          (hty b 0 w (hb 0) tyw) as [hw].
        exact (inhabits (redtmwf_refl (ty_cId tyb hz hw))).
      - intros n; destruct (hty b n z (hb n) tyz) as [hz],
          (hty b n w (hb n) tyw) as [hw].
        exact (inhabits (ty_cId (ty_lifts n tyb) hz hw)).
      - intros n; destruct (hty b n z (hb n) tyz) as [hz],
          (hty b n w (hb n) tyw) as [hw].
        exact (inhabits (redtm_liftId (ty_lifts n tyb) hz hw)). }
    refine (RedTmEq_U_intro_red _ _ (fun n => tId (tEl (lifts n a)) x y)
      (fun n => tId (tEl (lifts n a')) x' y') hj
      (hred a x y tya tyx tyy hL) (hred a' x' y' tya' tyx' tyy' hR)
      (fun _ => IdCode) (fun _ => IdCode) _ _ _ _).
    - intros n; destruct (RedTmEq_U_conv_lifts n haa') as [c],
        (escape_RedTyEq (hL n)) as [[_ _ cL]].
      constructor; apply convtm_cId; [exact c| |];
        (eapply convtm_conv; [eassumption|symmetry; exact cL]).
    - intros n; destruct (hty a n x (hL n) tyx) as [hx],
        (hty a n y (hL n) tyy) as [hy].
      exact (inhabits (redty_elId (ty_lifts n tya) hx hy)).
    - intros n; destruct (hty a' n x' (hR n) tyx') as [hx],
        (hty a' n y' (hR n) tyy') as [hy].
      exact (inhabits (redty_elId (ty_lifts n tya') hx hy)).
    - intros n m; apply (RedTyEq_Id (RedTmEq_U_El_lifts n m haa'));
        apply (RedTmEq_conv (l' := j) (hL n)); assumption.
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
