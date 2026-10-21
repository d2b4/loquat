(** Algorithmic typing of D5 is stable under weakening, over
    any conversion that is, and inference outputs a unique type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/AlgorithmicTypingProperties.v at commit
    9ca549d, its sections TypingWk and AlgoTypingDet, with the Σ and
    identity cases, as adapted for D2 in
    MLTTSigmaId.Algorithmic.TypingWeakening. The cases of universes,
    decodings, codes and lifts are written here.

    The file is D3's MLTTUniverses.Algorithmic.TypingWeakening, with the cases
    of unit, booleans, sums and their codes added.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll AlgorithmicJudgments
  AlgorithmicInstances.

(** ** Weakening *)

Section TypingWk.

  Context `{ta : tag} `{! ConvType ta}.
  Hypothesis conv_wk :
    forall Γ A B, [Γ |-[ta] A ≅ B] ->
    forall Δ (ρ : Δ ≤ Γ), [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].

  Import AlgorithmicTypingData.

  Let PTy (Γ : context) (A : term) := forall Δ (ρ : Δ ≤ Γ), [Δ |-[ta] A⟨ρ⟩].
  Let PInf (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ),
    [Δ |-[ta] t⟨ρ⟩ ▹ A⟨ρ⟩].
  Let PInfRed (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ),
    [Δ |-[ta] t⟨ρ⟩ ▹h A⟨ρ⟩].
  Let PCheck (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ),
  [Δ |-[ta] t⟨ρ⟩ ◃ A⟨ρ⟩].

  Theorem algo_typing_wk :
    AlgoTypingInductionConcl PTy PInf PInfRed PCheck.
  Proof.
    subst PTy PInf PInfRed PCheck.
    apply AlgoTypingInduction.
    - constructor.
    - intros * ? ? ? IHB **.
      cbn.
      econstructor.
      + now eauto.
      + now eapply IHB with(ρ := wk_up _ ρ).
    - intros.
      now econstructor.
    - now constructor.
    - intros * ? ? ? IHB **.
      rewrite <-wk_sig.
      econstructor.
      + now eauto.
      + now eapply IHB.
    - intros; rewrite <- wk_Id; econstructor; eauto.
    - now constructor.
    - now constructor.
    - intros; cbn; econstructor; eauto.
    - intros * ? IH **. cbn.
      econstructor. now eapply IH.
    - intros.
      eapply typing_meta_conv.
      + now econstructor ; eapply in_ctx_wk.
      + reflexivity.
    - intros * ? ? ? IHt ? ?.
      cbn.
      econstructor.
      + now eauto.
      + now eapply IHt with(ρ := wk_up _ ρ).
    - intros.
      cbn in *.
      eapply typing_meta_conv.
      + now econstructor.
      + now asimpl.
    - now econstructor.
    - now econstructor.
    - intros * ? IHn ? IHP ? IHz ? IHs *.
      cbn in *.
      eapply typing_meta_conv.
      1: econstructor.
      + eauto.
      + eapply IHP with (ρ := wk_up _ ρ).
      + eapply typing_meta_conv.
        1: eapply IHz.
        now bsimpl.
      + eapply typing_meta_conv.
        1: eapply IHs.
        unfold elimSuccHypTy.
        now bsimpl.
      + now bsimpl.
    - intros * ? IHe ? IHP *.
      cbn in *.
      eapply typing_meta_conv.
      1: econstructor.
      + eauto.
      + eapply IHP with (ρ := wk_up _ ρ).
      + now bsimpl.
    - intros * ???????? *.
      rewrite <- wk_pair, <-wk_sig.
      econstructor.
      1-3: now eauto.
      rewrite <- subst_ren_wk_up; eauto.
    - intros * ?? *.
      rewrite <- wk_fst; now econstructor.
    - intros ? A ?? ? IH *.
      rewrite <- wk_snd, (subst_ren_wk_up (A:=A)).
      econstructor.
      now eapply IH.
    - intros; rewrite <- wk_refl; econstructor; eauto.
    - intros; erewrite <- wk_idElim, subst_ren_wk_up2; econstructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ); eauto.
      + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
    - now econstructor.
    - now econstructor.
    - now econstructor.
    - intros * ? IHb ? IHP ? IHt ? IHf *.
      rewrite <- wk_boolElim, (subst_ren_wk_up (A := tBool)).
      econstructor.
      + eauto.
      + eapply IHP with (ρ := wk_up _ ρ).
      + eapply typing_meta_conv; [eapply IHt | now bsimpl].
      + eapply typing_meta_conv; [eapply IHf | now bsimpl].
    - intros; cbn; econstructor; eauto.
    - intros; cbn; econstructor; eauto.
    - intros * ? IHA ? IHB ? IHP ? IHl ? IHr ? IHs *.
      rewrite <- wk_sumElim, (subst_ren_wk_up (A := tSum A B)).
      econstructor.
      + eauto.
      + eauto.
      + now eapply (IHP _ (wk_up (tSum A B) ρ)).
      + eapply typing_meta_conv; [eapply (IHl _ (wk_up A ρ)) | now bsimpl].
      + eapply typing_meta_conv; [eapply (IHr _ (wk_up B ρ)) | now bsimpl].
      + now eapply IHs.
    - intros; now econstructor.
    - now econstructor.
    - now econstructor.
    - intros * ? ? ? IHB **.
      cbn.
      econstructor.
      + now eauto.
      + now eapply IHB with(ρ := wk_up _ ρ).
    - intros * ? ? ? IHB **.
      cbn.
      econstructor.
      + now eauto.
      + now eapply IHB with(ρ := wk_up _ ρ).
    - intros; cbn; econstructor; eauto.
    - now econstructor.
    - now econstructor.
    - intros; cbn; econstructor; eauto.
    - intros * ? IH **; cbn.
      econstructor; now eapply IH.
    - intros.
      econstructor.
      + eauto.
      + eauto using credalg_wk.
      + now eapply whnf_ren.
    - intros.
      econstructor.
      + eauto.
      + now eapply conv_wk.
  Qed.

  Corollary algo_typing_shift : AlgoTypingInductionConcl
  (fun (Γ : context) (A : term) => forall T, [Γ,, T |-[ta] A⟨↑⟩])
  (fun (Γ : context) (A t : term) => forall T, [Γ,, T |-[ta] t⟨↑⟩ ▹ A⟨↑⟩])
  (fun (Γ : context) (A t : term) => forall T, [Γ,, T |-[ta] t⟨↑⟩ ▹h A⟨↑⟩])
  (fun (Γ : context) (A t : term) => forall T, [Γ,, T |-[ta] t⟨↑⟩ ◃ A⟨↑⟩]).
  Proof.
  red.
  repeat match goal with |- _ × _ => split end.
  all: intros Γ * Hty T.
  all: eapply algo_typing_wk in Hty.
  all: specialize (Hty _ (@wk1 Γ T)).
  all: repeat rewrite <- (extRen_term _ _ (wk1_ren (Γ := Γ) (A := T))) ; refold.
  all: now eapply Hty.
  Qed.

End TypingWk.

(** ** Determinism of inference *)

Section AlgoTypingDet.

Context `{ta : tag} `{! ConvType ta}.

Import AlgorithmicTypingData.

Theorem algo_typing_det :
  AlgoTypingInductionConcl
    (fun _ _ => True)
    (fun Γ A t => forall A', [Γ |-[ta] t ▹ A'] -> A' = A)
    (fun Γ A t => forall A', [Γ |-[ta] t ▹h A'] -> A' = A)
    (fun _ _ _ => True).
Proof.
  apply AlgoTypingInduction.
  all: try easy.
  (* Inference: invert the other derivation, then compare the types its
     premises infer. *)
  1-29: intros until A'; intros Hconv; inversion Hconv; subst; clear Hconv;
    refold.
  all: try reflexivity.
  1: now eapply in_ctx_inj.
  1-9: match goal with
    | IH : forall A', [_ |-[ta] ?t ▹ A'] -> A' = _, H : [_ |-[ta] ?t ▹ _] |- _ =>
        apply IH in H; congruence
    | IH : forall A', [_ |-[ta] ?t ▹h A'] -> A' = _, H : [_ |-[ta] ?t ▹h _] |- _ =>
        apply IH in H; congruence
    end.
  intros * ? IH ?? ? Hconv.
  inversion Hconv ; subst ; clear Hconv ; refold.
  eapply IH in H2 ; subst.
  eapply whred_det ; tea.
Qed.

End AlgoTypingDet.
