(** Reflection of neutrals at the Π and Σ cases of D5's logical
    relation, given reflection at their domains and codomains: a
    neutral function is related to a convertible one when its
    applications are, η making the two convertible, and a neutral pair
    when its projections are.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d: funred,
    reflect_Pi, sigred, hconv_fst, hconv_snd and reflect_Sig, the
    conversion of the codomain at two related arguments coming from
    symmetry and transitivity of the relation.

    The file is D3's MLTTUniverses.LogicalRelation.NeutralParam,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Symmetry,
    MLTTTarget.LogicalRelation.Transitivity,
    MLTTTarget.LogicalRelation.Reduction,
    MLTTTarget.LogicalRelation.NeutralCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction NeutralCases.

Section NeutralParam.
  Context `{GenericTypingProperties}.

  Variables (l : nat) (T : term -> term -> term) (Γ : context) (A B : term)
    (P : ParamRedTy T Γ A B) (RA : DomRel Γ) (RB : CodRel Γ).

  Hypothesis hdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    LogRel l Δ (domL P)⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ).
  Hypothesis hcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    LogRel l Δ (codL P)[a .: (ρ >> tRel)] (codR P)[b .: (ρ >> tRel)]
      (RB Δ ρ a b).

  (** The codomain at two related arguments: both are related to the
      codomain on the right at the second, so to each other. *)
  Lemma cod_conv_args {Δ a b} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    RA Δ ρ a b ->
    inhabited ([Δ |- (codL P)[b .: (ρ >> tRel)] ≅ (codL P)[a .: (ρ >> tRel)]]).
  Proof.
    intros hab.
    pose proof (hd := hdom Δ ρ wfΔ).
    pose proof (LogRel_PER (proj1 (LogRel_trans hd (LogRel_sym hd)))) as hPER.
    assert (hbb : RA Δ ρ b b) by (etransitivity; [symmetry|]; exact hab).
    pose proof (h1 := hcod Δ a b ρ wfΔ hab).
    pose proof (h2 := hcod Δ b b ρ wfΔ hbb).
    destruct (escape (proj1 (LogRel_trans h2 (LogRel_sym h1)))) as [[_ _ hc]].
    constructor; exact hc.
  Qed.

  Lemma conv_outTy : [Γ |- A ≅ T (domL P) (codL P)].
  Proof. exact (red_whnf_conv (redL _ _ _ _ P) (eq _ _ _ _ P)). Qed.

  Lemma wf_ctx : [|- Γ].
  Proof. exact (wfc_wft (domTyL _ _ _ _ P)). Qed.

  Lemma subst_wk_id (Q a : term) : Q[a .: (wk_id (Γ := Γ)) >> tRel] = Q[a..].
  Proof. now bsimpl. Qed.

  Lemma subst1_wk {Δ} (ρ : Δ ≤ Γ) (Q a : term) :
    Q[a..]⟨ρ⟩ = Q[a⟨ρ⟩ .: (ρ >> tRel)].
  Proof. now bsimpl. Qed.

End NeutralParam.

Section ReflectPi.
  Context `{GenericTypingProperties}.

  Variables (l : nat) (Γ : context) (A B : term)
    (ΠA : ParamRedTy tProd Γ A B) (RA : DomRel Γ) (RB : CodRel Γ).

  Hypothesis hdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    LogRel l Δ (domL ΠA)⟨ρ⟩ (domR ΠA)⟨ρ⟩ (RA Δ ρ).
  Hypothesis hcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    LogRel l Δ (codL ΠA)[a .: (ρ >> tRel)] (codR ΠA)[b .: (ρ >> tRel)]
      (RB Δ ρ a b).
  Hypothesis ihdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    Reflects Δ (domL ΠA)⟨ρ⟩ (RA Δ ρ).
  Hypothesis ihcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    Reflects Δ (codL ΠA)[a .: (ρ >> tRel)] (RB Δ ρ a b).

  Lemma PiRedTmEq_reflect : Reflects Γ A (PiRedTmEq ΠA RA RB).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (conv_outTy _ _ _ _ ΠA) as hA.
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    assert (hnn : [Γ |- n ~ n : tProd (domL ΠA) (codL ΠA)])
      by (etransitivity; [exact hc|symmetry; exact hc]).
    assert (hnn' : [Γ |- n' ~ n' : tProd (domL ΠA) (codL ΠA)])
      by (etransitivity; [symmetry; exact hc|exact hc]).
    pose proof (wf_ctx _ _ _ _ ΠA) as wfΓ.
    pose proof (domTyL _ _ _ _ ΠA) as hdTy.
    assert (wfΓd : [|- Γ ,, domL ΠA]) by (apply wfc_cons; assumption).
    set (ρ1 := wk1 (Γ := Γ) (domL ΠA)).
    assert (hv0 : [Γ ,, domL ΠA |- tRel 0 : (domL ΠA)⟨ρ1⟩])
      by (unfold ρ1; rewrite wk1_ren_on; exact (ty_var0 hdTy)).
    pose proof (hv := ihdom _ ρ1 wfΓd (tRel 0) (tRel 0) eq_refl eq_refl hv0 hv0
      (convneu_var hv0)).
    destruct (escapeTm (hdom _ ρ1 wfΓd) hv) as [[_ _ hv0c]].
    pose proof (happ := ihcod _ _ _ ρ1 wfΓd hv (tApp n⟨ρ1⟩ (tRel 0))
      (tApp n'⟨ρ1⟩ (tRel 0)) eq_refl eq_refl
      (ty_app_ren ρ1 tyn hA hv0) (ty_app_ren ρ1 tyn' hA hv0)
      (convneu_app_ren ρ1 h hA hv0c)).
    destruct (escapeTm (hcod _ _ _ ρ1 wfΓd hv) happ) as [[_ _ heta]].
    unfold ρ1 in heta; rewrite var0_wk1_id, 2!wk1_ren_on in heta.
    apply (Build_PiRedTmEq _ _ _ _ _ _ _ _ n n').
    all: try first [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')
      |(apply NeLRFun; exact hnn)|(apply NeLRFun; exact hnn')].
    - apply (convtm_eta (Prod := tProd)); [exact hdTy|exact (codTyL _ _ _ _ ΠA)|exact hn
        |constructor; exact hnn|exact hn'|constructor; exact hnn'|exact heta].
    - intros Δ a b ρ wfΔ hab.
      destruct (escapeTm (hdom Δ ρ wfΔ) hab) as [[ha hb habc]].
      destruct (cod_conv_args _ _ _ _ _ ΠA RA RB hdom hcod ρ wfΔ hab)
        as [hcb].
      apply (ihcod Δ a b ρ wfΔ hab); [reflexivity|reflexivity| | |].
      + exact (ty_app_ren ρ tyn hA ha).
      + exact (ty_conv (ty_app_ren ρ tyn' hA hb) hcb).
      + exact (convneu_app_ren ρ h hA habc).
  Qed.

End ReflectPi.

Section ReflectSig.
  Context `{GenericTypingProperties}.

  Variables (l : nat) (Γ : context) (A B : term)
    (ΣA : ParamRedTy tSig Γ A B) (RA : DomRel Γ) (RB : CodRel Γ).

  Hypothesis hdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    LogRel l Δ (domL ΣA)⟨ρ⟩ (domR ΣA)⟨ρ⟩ (RA Δ ρ).
  Hypothesis hcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    LogRel l Δ (codL ΣA)[a .: (ρ >> tRel)] (codR ΣA)[b .: (ρ >> tRel)]
      (RB Δ ρ a b).
  Hypothesis ihdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    Reflects Δ (domL ΣA)⟨ρ⟩ (RA Δ ρ).
  Hypothesis ihcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    Reflects Δ (codL ΣA)[a .: (ρ >> tRel)] (RB Δ ρ a b).

  Lemma SigRedTmEq_reflect : Reflects Γ A (SigRedTmEq ΣA RA RB).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (conv_outTy _ _ _ _ ΣA) as hA.
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    assert (hnn : [Γ |- n ~ n : tSig (domL ΣA) (codL ΣA)])
      by (etransitivity; [exact hc|symmetry; exact hc]).
    assert (hnn' : [Γ |- n' ~ n' : tSig (domL ΣA) (codL ΣA)])
      by (etransitivity; [symmetry; exact hc|exact hc]).
    pose proof (wf_ctx _ _ _ _ ΣA) as wfΓ.
    (* The first projections. *)
    assert (hfst : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      RA Δ ρ (tFst n⟨ρ⟩) (tFst n'⟨ρ⟩)).
    { intros Δ ρ wfΔ; apply (ihdom Δ ρ wfΔ); [reflexivity|reflexivity| | |];
        rewrite ?wk_fst.
      - exact (ty_wk ρ wfΔ (ty_fst hn)).
      - exact (ty_wk ρ wfΔ (ty_fst hn')).
      - exact (convneu_wk ρ wfΔ (convneu_fst hc)). }
    (* The second projections. *)
    assert (hsnd : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      RB Δ ρ (tFst n⟨ρ⟩) (tFst n'⟨ρ⟩) (tSnd n⟨ρ⟩) (tSnd n'⟨ρ⟩)).
    { intros Δ ρ wfΔ.
      destruct (cod_conv_args _ _ _ _ _ ΣA RA RB hdom hcod ρ wfΔ
        (hfst Δ ρ wfΔ)) as [hcb].
      apply (ihcod Δ _ _ ρ wfΔ (hfst Δ ρ wfΔ)); [reflexivity|reflexivity
        | | |]; rewrite ?wk_fst, ?wk_snd.
      - pose proof (ty_wk ρ wfΔ (ty_snd hn)) as h'.
        rewrite subst1_wk in h'; exact h'.
      - pose proof (ty_wk ρ wfΔ (ty_snd hn')) as h'.
        rewrite subst1_wk in h'; exact (ty_conv h' hcb).
      - pose proof (convneu_wk ρ wfΔ (convneu_snd hc)) as h'.
        rewrite subst1_wk in h'; exact h'. }
    destruct (escapeTm (hdom Γ wk_id wfΓ) (hfst Γ wk_id wfΓ)) as [[_ _ hfc]].
    destruct (escapeTm (hcod Γ _ _ wk_id wfΓ (hfst Γ wk_id wfΓ))
      (hsnd Γ wk_id wfΓ)) as [[_ _ hsc]].
    rewrite (wk_id_ren_on Γ n), (wk_id_ren_on Γ n'),
      (wk_id_ren_on Γ (domL ΣA)) in hfc.
    rewrite (wk_id_ren_on Γ n), (wk_id_ren_on Γ n'), subst_wk_id in hsc.
    apply (Build_SigRedTmEq _ _ _ _ _ _ _ _ n n').
    all: try first [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')
      |(apply NeLRPair; exact hnn)|(apply NeLRPair; exact hnn')
      |exact hfst|exact hsnd].
    apply (convtm_eta_sig (Sig := tSig)); [exact (domTyL _ _ _ _ ΣA)|exact (codTyL _ _ _ _ ΣA)
      |exact hn|constructor; exact hnn|exact hn'|constructor; exact hnn'
      |exact hfc|exact hsc].
  Qed.

End ReflectSig.
