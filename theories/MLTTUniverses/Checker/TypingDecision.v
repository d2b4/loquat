(** Decision of algorithmic typing of D3 with typed algorithmic
    conversion, in a well-formed context: inference, inference of a
    weak-head normal type, checking against a well-formed type, and
    well-formedness of types, by structural recursion on the term.
    D3's soundness gives [inhabited] declarative judgments, so the
    context and the type checked against are given as such.

    Source: Adapted from MLTTSigmaId.Checker.TypingDecision, which
    follows LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d: the
    typing functions of theories/Checkers/Functions.v and the section
    TypingTerminates of theories/Checkers/Termination.v. D3's types
    are not terms, so the rule that a term inferring the universe is a
    type is gone; the cases of universes, decodings, codes and lifts
    are written here.

    System: MLTTUniverses. Layer: algorithms.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.AlgorithmicJudgments,
    MLTTUniverses.AlgorithmicInstances,
    MLTTUniverses.Algorithmic.ConvConvBasics,
    MLTTUniverses.Checker.DecisionBasics,
    MLTTUniverses.Checker.TypingDecisionBasics,
    MLTTUniverses.Checker.CheckDecision, Stdlib.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Compare_dec.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTUniverses.Algorithmic Require Import ConvConvBasics.
From Loquat.MLTTUniverses.Checker Require Import DecisionBasics
  TypingDecisionBasics CheckDecision.

Import DeclarativeTypingData AlgorithmicTypingData AlgorithmicTypedConvData.

(** ** The decision, by recursion on the term *)

Definition _typing_dec t : forall Γ, inhabited ([|-[de] Γ]) ->
  infer_dec (fun A => [Γ |-[al] t ▹ A]) × dec ([Γ |-[al] t]).
Proof.
  induction t as [n|l|A IHA B IHB|A IHA t IHt|f IHf a IHa| | |t IHt
    |P IHP hz IHz hs IHs n IHn| |P IHP e IHe|A IHA B IHB
    |A IHA B IHB a IHa b IHb|p IHp|p IHp|A IHA x IHx y IHy|A IHA x IHx
    |A IHA x IHx P IHP hr IHhr y IHy e IHe|a IHa|l j|l|l|a IHa b IHb
    |a IHa b IHb|a IHa x IHx y IHy|a IHa] ;
    intros Γ wΓ.
  (* variables *)
  - split ; [|no_wf].
    destruct (in_ctx_dec Γ n) as [[d Hd]|Hn].
    + left ; exists d ; now constructor.
    + right ; intros A H ; inversion H ; subst ; eauto.
  (* universes *)
  - split ; [no_typing|left ; constructor].
  (* Π *)
  - split ; [no_typing|].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros H ; inversion H ; subst ; eauto.
    destruct (snd (IHB _ (ctx_ext wΓ HA))) as [HB|HB].
    + left ; now constructor.
    + right ; intros H ; inversion H ; subst ; eauto.
  (* abstraction *)
  - split ; [|no_wf].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (fst (IHt _ (ctx_ext wΓ HA))) as [[B HB]|HB].
    + left ; exists (tProd A B) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* application *)
  - split ; [|no_wf].
    destruct (infer_red_dec Γ f wΓ (fst (IHf Γ wΓ))) as [[T HT]|HT].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct T ; try solve [infr_other HT].
    destruct (check_dec Γ a T1 wΓ (app_dom wΓ HT) (fst (IHa Γ wΓ)))
      as [Ha|Ha].
    + left ; eexists ; now econstructor.
    + right ; intros T H ; inversion H ; subst ; apply Ha.
      match goal with H' : InferRedAlg _ _ _ |- _ =>
        pose proof (infer_red_det _ _ _ _ HT H') as Heq ;
        inversion Heq ; subst ; now eauto end.
  (* natural numbers *)
  - split ; [no_typing|left ; constructor].
  (* zero *)
  - split ; [|no_wf].
    left ; exists tNat ; now constructor.
  (* successor *)
  - split ; [|no_wf].
    destruct (infer_red_is_dec Γ t tNat wΓ (fst (IHt Γ wΓ))) as [Ht|Ht].
    + left ; exists tNat ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the recursor *)
  - split ; [|no_wf].
    destruct (infer_red_is_dec Γ n tNat wΓ (fst (IHn Γ wΓ))) as [Hn|Hn].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHP _ (ctx_ext wΓ (wfTypeNat (Γ := Γ))))) as [HP|HP].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ hz P[tZero..] wΓ (natElim_zero wΓ HP)
      (fst (IHz Γ wΓ))) as [Hz|Hz].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ hs (elimSuccHypTy P) wΓ (natElim_succ wΓ HP)
      (fst (IHs Γ wΓ))) as [Hs|Hs].
    + left ; exists P[n..] ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the empty type *)
  - split ; [no_typing|left ; constructor].
  (* the eliminator of the empty type *)
  - split ; [|no_wf].
    destruct (infer_red_is_dec Γ e tEmpty wΓ (fst (IHe Γ wΓ))) as [He|He].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHP _ (ctx_ext wΓ (wfTypeEmpty (Γ := Γ))))) as [HP|HP].
    + left ; exists P[e..] ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* Σ *)
  - split ; [no_typing|].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros H ; inversion H ; subst ; eauto.
    destruct (snd (IHB _ (ctx_ext wΓ HA))) as [HB|HB].
    + left ; now constructor.
    + right ; intros H ; inversion H ; subst ; eauto.
  (* pairs *)
  - split ; [|no_wf].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHB _ (ctx_ext wΓ HA))) as [HB|HB].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ a A wΓ (wf_sound wΓ HA) (fst (IHa Γ wΓ)))
      as [Ha|Ha].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ b B[a..] wΓ (pair_snd wΓ HA HB Ha)
      (fst (IHb Γ wΓ))) as [Hb|Hb].
    + left ; exists (tSig A B) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* first projection *)
  - split ; [|no_wf].
    destruct (infer_red_dec Γ p wΓ (fst (IHp Γ wΓ))) as [[T HT]|HT].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct T ; try solve [infr_other HT].
    left ; eexists ; now econstructor.
  (* second projection *)
  - split ; [|no_wf].
    destruct (infer_red_dec Γ p wΓ (fst (IHp Γ wΓ))) as [[T HT]|HT].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct T ; try solve [infr_other HT].
    left ; eexists ; now econstructor.
  (* identity types *)
  - split ; [no_typing|].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ x A wΓ (wf_sound wΓ HA) (fst (IHx Γ wΓ)))
      as [Hx|Hx].
    2: right ; intros H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ y A wΓ (wf_sound wΓ HA) (fst (IHy Γ wΓ)))
      as [Hy|Hy].
    + left ; now constructor.
    + right ; intros H ; inversion H ; subst ; eauto.
  (* refl *)
  - split ; [|no_wf].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ x A wΓ (wf_sound wΓ HA) (fst (IHx Γ wΓ)))
      as [Hx|Hx].
    + left ; exists (tId A x x) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* J *)
  - split ; [|no_wf].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ x A wΓ (wf_sound wΓ HA) (fst (IHx Γ wΓ)))
      as [Hx|Hx].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHP _ (idElim_ctx wΓ HA Hx))) as [HP|HP].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ hr P[tRefl A x .: x..] wΓ
      (idElim_refl wΓ HA Hx HP) (fst (IHhr Γ wΓ))) as [Hr|Hr].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ y A wΓ (wf_sound wΓ HA) (fst (IHy Γ wΓ)))
      as [Hy|Hy].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ e (tId A x y) wΓ (id_ty wΓ HA Hx Hy)
      (fst (IHe Γ wΓ))) as [He|He].
    + left ; exists P[e .: y..] ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* decodings *)
  - split ; [no_typing|].
    destruct (infer_univ_dec Γ a wΓ (fst (IHa Γ wΓ))) as [[l Ha]|Ha].
    + left ; now econstructor.
    + right ; intros H ; inversion H ; subst ; eauto.
  (* the code of a universe *)
  - split ; [|no_wf].
    destruct (lt_dec j l) as [Hj|Hj].
    + left ; exists (U l) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the code of the natural numbers *)
  - split ; [|no_wf].
    left ; exists (U l) ; now constructor.
  (* the code of the empty type *)
  - split ; [|no_wf].
    left ; exists (U l) ; now constructor.
  (* the code of Π *)
  - split ; [|no_wf].
    destruct (infer_univ_dec Γ a wΓ (fst (IHa Γ wΓ))) as [[l Ha]|Ha].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (infer_red_is_dec (Γ,, tEl a) b (U l) (ctx_ext_el wΓ Ha)
      (fst (IHb _ (ctx_ext_el wΓ Ha)))) as [Hb|Hb].
    + left ; exists (U l) ; now constructor.
    + code_other a Ha.
  (* the code of Σ *)
  - split ; [|no_wf].
    destruct (infer_univ_dec Γ a wΓ (fst (IHa Γ wΓ))) as [[l Ha]|Ha].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (infer_red_is_dec (Γ,, tEl a) b (U l) (ctx_ext_el wΓ Ha)
      (fst (IHb _ (ctx_ext_el wΓ Ha)))) as [Hb|Hb].
    + left ; exists (U l) ; now constructor.
    + code_other a Ha.
  (* the code of identity types *)
  - split ; [|no_wf].
    destruct (infer_univ_dec Γ a wΓ (fst (IHa Γ wΓ))) as [[l Ha]|Ha].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ x (tEl a) wΓ (el_ty wΓ Ha) (fst (IHx Γ wΓ)))
      as [Hx|Hx].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ y (tEl a) wΓ (el_ty wΓ Ha) (fst (IHy Γ wΓ)))
      as [Hy|Hy].
    + left ; exists (U l) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the lift of a code *)
  - split ; [|no_wf].
    destruct (infer_univ_dec Γ a wΓ (fst (IHa Γ wΓ))) as [[l Ha]|Ha].
    + left ; exists (U (S l)) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
Defined. (* computes: a decider, run by reduction *)
