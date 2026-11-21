(** Stability of the declarative judgments of D5-Ind under well-
    formed weakenings: typing, type formation, both conversions and the
    telescope judgments are preserved by renaming into a larger
    well-formed context, the signature's declarations scoped. D5's
    (MLTTTarget/TypingProperties/DeclarativeProperties.v), with the
    cases of the families and the telescopes, which are
    MLTTTarget_Ind.TypingProperties.WeakeningCasesFamily's. As in D5,
    the cases of Σ and identity types are LibLogRel.WeakeningCasesSigId's,
    those of the universes LibLogRel.WeakeningCasesUniv's, and those of
    the unit type, booleans and sums LibLogRel.WeakeningCasesSum's, each
    at the instance of its rules given here.

    Source: Adapted from D5's DeclarativeProperties.v, itself adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d.

    System: MLTTTarget_Ind. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget_Ind.TypingProperties Require Import WeakeningCasesFamily.
From Loquat.LibLogRel Require Import GenericProperties.
From Loquat.LibLogRel Require Import WeakeningCasesSigId WeakeningCasesUniv
  WeakeningCasesSum.

Import DeclarativeTypingData.

(** The declarative rules that LibLogRel's cases of Σ and identity
    types apply. *)
#[local] Instance WkSigIdRules_de {Σ : Signature} : WkSigIdRules (term := term) (ta := de) :=
  {| wkr_concons := @concons Σ; wkr_wfId := @wftTypeId Σ; wkr_var := @wfVar Σ;
     wkr_pair := @wfTermPair Σ; wkr_fst := @wfTermFst Σ; wkr_snd := @wfTermSnd Σ;
     wkr_refl := @wfTermRefl Σ; wkr_idElim := @wfTermIdElim Σ;
     wkr_pairCong := @TermPairCong Σ; wkr_pairEta := @TermPairEta Σ;
     wkr_fstCong := @TermFstCong Σ; wkr_fstBeta := @TermFstBeta Σ;
     wkr_sndCong := @TermSndCong Σ; wkr_sndBeta := @TermSndBeta Σ;
     wkr_reflCong := @TermReflCong Σ; wkr_idElimCong := @TermIdElim Σ;
     wkr_idElimRefl := @TermIdElimRefl Σ |}.

(** The codes' formers, as GenericTypingProperties gives them, and the
    declarative rules that LibLogRel's cases of the universes apply. *)
#[local] Hint Extern 0 (LevelFormers.HasCProd _) => exact cProd : typeclass_instances.
#[local] Hint Extern 0 (LevelFormers.HasCSig _) => exact cSig : typeclass_instances.
#[local] Hint Extern 0 (LevelFormers.HasCId _) => exact cId : typeclass_instances.

#[local] Instance WkUnivRules_de {Σ : Signature} : WkUnivRules (term := term) (ta := de) :=
  {| wku_el := @wfTypeEl Σ; wku_cprod := @wfTermcProd Σ; wku_csig := @wfTermcSig Σ;
     wku_cid := @wfTermcId Σ; wku_clift := @wfTermcLift Σ;
     wku_elCong := @TypeElCong Σ; wku_elProd := @TypeElProd Σ;
     wku_elSig := @TypeElSig Σ; wku_elId := @TypeElId Σ;
     wku_elLift := @TypeElLift Σ; wku_cprodCong := @TermcProdCong Σ;
     wku_csigCong := @TermcSigCong Σ; wku_cidCong := @TermcIdCong Σ;
     wku_cliftCong := @TermcLiftCong Σ; wku_cliftProd := @TermcLiftProd Σ;
     wku_cliftSig := @TermcLiftSig Σ; wku_cliftId := @TermcLiftId Σ |}.

(** The formers of the unit type, booleans and sums, as
    GenericTypingProperties gives them, and the declarative rules that
    LibLogRel's cases of these types apply. *)
#[local] Hint Extern 0 (SumFormers.HasUnit _) => exact tUnit : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasTt _) => exact tTt : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasBool _) => exact tBool : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasTrue _) => exact tTrue : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasFalse _) => exact tFalse : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasBoolElim _) => exact tBoolElim : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasSum _) => exact tSum : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasInl _) => exact tInl : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasInr _) => exact tInr : typeclass_instances.
#[local] Hint Extern 0 (SumFormers.HasSumElim _) => exact tSumElim : typeclass_instances.

#[local] Instance WkSumRules_de {Σ : Signature} : WkSumRules (term := term) (ta := de) :=
  {| wks_bool := @wfTypeBool Σ; wks_sum := @wfTypeSum Σ;
     wks_boolElim := @wfTermBoolElim Σ; wks_inl := @wfTermInl Σ;
     wks_inr := @wfTermInr Σ; wks_sumElim := @wfTermSumElim Σ;
     wks_sumCong := @TypeSumCong Σ; wks_unitEta := @TermUnitEta Σ;
     wks_boolElimCong := @TermBoolElimCong Σ;
     wks_boolElimTrue := @TermBoolElimTrue Σ;
     wks_boolElimFalse := @TermBoolElimFalse Σ; wks_inlCong := @TermInlCong Σ;
     wks_inrCong := @TermInrCong Σ; wks_sumElimCong := @TermSumElimCong Σ;
     wks_sumElimInl := @TermSumElimInl Σ; wks_sumElimInr := @TermSumElimInr Σ |}.

(** ** Stability by weakening *)

Section TypingWk.
  Context {Σ : Signature} {HΣ : SignatureScoped}.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- A⟨ρ⟩].
  Let PTm (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- t⟨ρ⟩ : A⟨ρ⟩].
  Let PTyEq (Γ : context) (A B : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩].

  Theorem typing_wk :
    WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq wk_tele wk_tele_conv.
  Proof.
    subst PCon PTy PTm PTyEq PTmEq.
    apply WfDeclInduction.
    - trivial.
    - trivial.
    - intros ** ; cbn ; now constructor.
    - intros Γ A B HA IHA HB IHB Δ ρ HΔ.
      econstructor ; fold ren_term.
      1: now eapply IHA.
      eapply IHB with (ρ := wk_up _ ρ).
      now constructor.
    - intros; now constructor.
    - intros; now constructor.
    - intros ?????? ih ** ; rewrite <- wk_sig.
      constructor; eauto.
      eapply ih; constructor; eauto.
    - intros * _ IHA _ IHx _ IHy **; rewrite <- wk_Id.
      constructor; eauto.
    - intros; now constructor.
    - intros; now constructor.
    - intros * _ ihA _ ihB.
      exact (wk_ty_sum _ _ _ ihA ihB).
    - intros * _ iha.
      exact (wk_ty_el _ _ _ iha).
    - intros * HD _ _ _ ihps _ ihixs.
      exact (wk_ty_ind _ _ _ _ _ HD ihps ihixs).
    - intros * _ IHΓ Hnth ? * ?.
      eapply typing_meta_conv.
      1: econstructor ; tea.
      1: eapply in_ctx_wk ; tea.
      reflexivity.
    - intros * _ IHA _ IHt ? ρ ?.
      econstructor.
      1: now eapply IHA.
      eapply IHt with (ρ := wk_up _ ρ).
      econstructor ; tea.
      now eapply IHA.
    - intros * _ IHf _ IHu ? ρ ?.
      cbn.
      red in IHf.
      cbn in IHf.
      eapply typing_meta_conv.
      1: econstructor.
      1: now eapply IHf.
      1: now eapply IHu.
      now asimpl.
    - intros; now constructor.
    - intros; cbn; econstructor; eauto.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **; cbn.
      erewrite subst_ren_wk_up; eapply wfTermNatElim.
      * eapply ihP; econstructor; tea; now econstructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros * ? ihP ? ihe **; cbn.
      erewrite subst_ren_wk_up; eapply wfTermEmptyElim.
      * eapply ihP; econstructor; tea; now econstructor.
      * now eapply ihe.
    - exact wk_tm_pair.
    - exact wk_tm_fst.
    - exact wk_tm_snd.
    - exact wk_tm_refl.
    - exact wk_tm_IdElim.
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros * _ ihP _ iht _ ihf _ ihb.
      exact (wk_tm_boolElim _ _ _ _ _ ihP iht ihf ihb).
    - intros * _ ihA _ ihB _ iha.
      exact (wk_tm_inl _ _ _ _ ihA ihB iha).
    - intros * _ ihA _ ihB _ ihb.
      exact (wk_tm_inr _ _ _ _ ihA ihB ihb).
    - intros * _ ihA _ ihB _ ihP _ ihl _ ihr _ ihs.
      exact (wk_tm_sumElim _ _ _ _ _ _ _ ihA ihB ihP ihl ihr ihs).
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros * _ iha _ ihb.
      exact (wk_tm_cprod _ _ _ _ iha ihb).
    - intros * _ iha _ ihb.
      exact (wk_tm_csig _ _ _ _ iha ihb).
    - intros * _ iha _ ihx _ ihy.
      exact (wk_tm_cid _ _ _ _ _ iha ihx ihy).
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros * _ iha _ ihb ** ; cbn.
      econstructor ; [now eapply iha | now eapply ihb].
    - intros * _ iha.
      exact (wk_tm_clift _ _ _ iha).
    - intros * _ IHt _ IHAB ? ρ ?.
      econstructor.
      1: now eapply IHt.
      now eapply IHAB.
    - intros * HD Hc _ _ _ ihps _ ihxs.
      exact (wk_tm_con _ _ _ _ _ _ _ HD Hc ihps ihxs).
    - intros * HD _ ihps _ ihP Hbs _ ihbs _ ihixs _ iht.
      exact (wk_tm_elim _ _ _ _ _ _ _ _ _ HD ihps ihP Hbs ihbs ihixs iht).
    - intros Γ A A' B B' _ IHA _ IHAA' _ IHBB' ? ρ ?.
      cbn.
      econstructor.
      + now eapply IHA.
      + now eapply IHAA'.
      + eapply IHBB' with (ρ := wk_up _ ρ).
        econstructor ; tea.
        now eapply IHA.
    - intros ?????????? ih **.
      do 2 rewrite <- wk_sig; constructor; eauto.
      eapply ih; constructor; eauto.
    - intros * _ IHA _ IHx _ IHy **.
      rewrite <- 2!wk_Id; constructor; eauto.
    - intros * _ ihA _ ihB.
      exact (wk_tyeq_sum _ _ _ _ _ ihA ihB).
    - intros * _ IHA ? ρ ?.
      eapply TypeRefl.
      now eapply IHA.
    - intros * _ iha.
      exact (wk_tyeq_el _ _ _ _ iha).
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros * _ iha _ ihb.
      exact (wk_tyeq_el_prod _ _ _ _ iha ihb).
    - intros * _ iha _ ihb.
      exact (wk_tyeq_el_sig _ _ _ _ iha ihb).
    - intros * _ iha _ ihx _ ihy.
      exact (wk_tyeq_el_id _ _ _ _ _ iha ihx ihy).
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros * _ iha _ ihb ** ; cbn.
      econstructor ; [now eapply iha | now eapply ihb].
    - intros * _ iha.
      exact (wk_tyeq_el_lift _ _ _ iha).
    - intros * _ IH ? ρ ?.
      now econstructor ; eapply IH.
    - intros * _ IHA _ IHB ? ρ ?.
      eapply TypeTrans.
      + now eapply IHA.
      + now eapply IHB.
    - intros * HD _ _ _ ihps _ ihixs.
      exact (wk_tyeq_ind _ _ _ _ _ _ _ HD ihps ihixs).
    - intros Γ u t A B _ IHA _ IHt _ IHu ? ρ ?.
      cbn.
      eapply convtm_meta_conv.
      1: econstructor.
      + now eapply IHA.
      + eapply IHt with (ρ := wk_up _ ρ).
        econstructor ; tea.
        now eapply IHA.
      + now eapply IHu.
      + now asimpl.
      + now asimpl.
    - intros Γ u u' f f' A B _ IHf _ IHu ? ρ ?.
      cbn.
      red in IHf.
      cbn in IHf.
      eapply convtm_meta_conv.
      1: econstructor.
      + now eapply IHf.
      + now eapply IHu.
      + now asimpl.
      + now asimpl.
    - intros * _ IHA _ IHA' _ IHA'' _ IHe ? ρ ?.
      cbn; econstructor; try easy.
      apply (IHe _ (wk_up _ ρ)).
      now constructor.
    - intros * _ IHf ? ρ ?.
      cbn.
      rewrite <- shift_upRen.
      now apply TermFunEta, IHf.
    - intros * ? ih **; cbn; constructor; now apply ih.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **; cbn.
      erewrite subst_ren_wk_up.
      eapply TermNatElimCong.
      * eapply ihP; constructor; tea; now constructor.
      * eapply convtm_meta_conv.
        1: now eapply ihhz.
        2: reflexivity.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros * ? ihP ? ihhz ? ihhs **.
      erewrite subst_ren_wk_up.
      eapply TermNatElimZero; fold ren_term.
      * eapply ihP; constructor; tea; now constructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **.
      erewrite subst_ren_wk_up.
      eapply TermNatElimSucc; fold ren_term.
      * eapply ihP; constructor; tea; now constructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros * ? ihP ? ihe **; cbn.
      erewrite subst_ren_wk_up.
      eapply TermEmptyElimCong.
      * eapply ihP; constructor; tea; now constructor.
      * now eapply ihe.
    - exact wk_tmeq_pair.
    - exact wk_tmeq_pair_eta.
    - exact wk_tmeq_fst.
    - exact wk_tmeq_fst_beta.
    - exact wk_tmeq_snd.
    - exact wk_tmeq_snd_beta.
    - exact wk_tmeq_refl.
    - exact wk_tmeq_IdElim.
    - exact wk_tmeq_IdElimRefl.
    - intros * _ iht _ iht'.
      exact (wk_tmeq_unit_eta _ _ _ iht iht').
    - intros * _ ihP _ iht _ ihf _ ihb.
      exact (wk_tmeq_boolElim _ _ _ _ _ _ _ _ _ ihP iht ihf ihb).
    - intros * _ ihP _ iht _ ihf.
      exact (wk_tmeq_boolElimTrue _ _ _ _ ihP iht ihf).
    - intros * _ ihP _ iht _ ihf.
      exact (wk_tmeq_boolElimFalse _ _ _ _ ihP iht ihf).
    - intros * _ ihA _ ihB _ iha.
      exact (wk_tmeq_inl _ _ _ _ _ _ _ ihA ihB iha).
    - intros * _ ihA _ ihB _ ihb.
      exact (wk_tmeq_inr _ _ _ _ _ _ _ ihA ihB ihb).
    - intros * _ ihA _ ihB _ ihAA _ ihBB _ ihP _ ihl _ ihr _ ihs.
      exact (wk_tmeq_sumElim _ _ _ _ _ _ _ _ _ _ _ _ _
        ihA ihB ihAA ihBB ihP ihl ihr ihs).
    - intros * _ ihA _ ihB _ ihP _ ihl _ ihr _ ihA' _ ihB' _ ihAA _ ihBB _ iha.
      exact (wk_tmeq_sumElimInl _ _ _ _ _ _ _ _ _
        ihA ihB ihP ihl ihr ihA' ihB' ihAA ihBB iha).
    - intros * _ ihA _ ihB _ ihP _ ihl _ ihr _ ihA' _ ihB' _ ihAA _ ihBB _ ihb.
      exact (wk_tmeq_sumElimInr _ _ _ _ _ _ _ _ _
        ihA ihB ihP ihl ihr ihA' ihB' ihAA ihBB ihb).
    - intros * _ iha _ iha' _ ihb.
      exact (wk_tmeq_cprod _ _ _ _ _ _ iha iha' ihb).
    - intros * _ iha _ iha' _ ihb.
      exact (wk_tmeq_csig _ _ _ _ _ _ iha iha' ihb).
    - intros * _ iha _ ihx _ ihy.
      exact (wk_tmeq_cid _ _ _ _ _ _ _ _ iha ihx ihy).
    - intros * _ iha _ ihb ** ; cbn.
      econstructor ; [now eapply iha | now eapply ihb].
    - intros * _ iha.
      exact (wk_tmeq_clift _ _ _ _ iha).
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros * _ iha _ ihb.
      exact (wk_tmeq_clift_prod _ _ _ _ iha ihb).
    - intros * _ iha _ ihb.
      exact (wk_tmeq_clift_sig _ _ _ _ iha ihb).
    - intros * _ iha _ ihx _ ihy.
      exact (wk_tmeq_clift_id _ _ _ _ _ iha ihx ihy).
    - intros ** ; cbn ; now constructor.
    - intros ** ; cbn ; now constructor.
    - intros * _ iha _ ihb ** ; cbn.
      econstructor ; [now eapply iha | now eapply ihb].
    - intros * _ IHt ? ρ ?.
      now econstructor.
    - intros * _ IHt _ IHA ? ρ ?.
      now econstructor.
    - intros * _ IHt ? ρ ?.
      now econstructor.
    - intros * _ IHt _ IHt' ? ρ ?.
      now econstructor.
    - intros * HD Hc _ _ _ ihps _ ihxs.
      exact (wk_tmeq_con _ _ _ _ _ _ _ _ _ HD Hc ihps ihxs).
    - intros * HD _ ihps _ ihP Hbs Hbs' _ ihbs _ ihixs _ iht.
      exact (wk_tmeq_elim _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD ihps ihP Hbs Hbs' ihbs
        ihixs iht).
    - intros * HD Hc _ ihps _ ihP Hbs _ ihbs _ ihxs.
      exact (wk_tmeq_iota _ _ _ _ _ _ _ _ _ _ HD Hc ihps ihP Hbs ihbs ihxs).
    - intros; apply wk_tele_nil.
    - intros * _ iht _ ihts.
      exact (wk_tele_cons _ _ _ _ _ _ iht ihts).
    - intros; apply wk_tele_conv_nil.
    - intros * _ iht _ ihts.
      exact (wk_tele_conv_cons _ _ _ _ _ _ _ _ iht ihts).
  Qed.

End TypingWk.
