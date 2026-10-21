(** Decision of algorithmic typing of D5 with typed algorithmic
    conversion, in a well-formed context: inference, inference of a
    weak-head normal type, checking against a well-formed type, and
    well-formedness of types, by structural recursion on the term.
    D5's soundness gives [inhabited] declarative judgments, so the
    context and the type checked against are given as such.

    Source: Adapted from MLTTSigmaId.Checker.TypingDecision, which
    follows LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d: the
    typing functions of theories/Checkers/Functions.v and the section
    TypingTerminates of theories/Checkers/Termination.v. D3's types
    are not terms, so the rule that a term inferring the universe is a
    type is gone; the cases of universes, decodings, codes and lifts
    are written here.

    The file is D3's MLTTUniverses.Checker.TypingDecision, with the
    cases of unit, booleans, sums and their codes. It is over 250 lines
    and stays whole, as one induction.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Checker.DecisionBasics,
    MLTTTarget.Checker.TypingDecisionBasics,
    MLTTTarget.Checker.CheckDecision, Stdlib.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Compare_dec.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.Algorithmic Require Import ConvConvBasics.
From Loquat.MLTTTarget.Checker Require Import DecisionBasics
  TypingDecisionBasics CheckDecision.

Import DeclarativeTypingData AlgorithmicTypingData AlgorithmicTypedConvData.

(** ** The decision, by recursion on the term *)

Definition _typing_dec t : forall Γ, inhabited ([|-[de] Γ]) ->
  infer_dec (fun A => [Γ |-[al] t ▹ A]) × dec ([Γ |-[al] t]).
Proof.
  induction t as [n|l|A IHA B IHB|A IHA t IHt|f IHf a IHa| | |t IHt
    |P IHP hz IHz hs IHs n IHn| |P IHP e IHe|A IHA B IHB
    |A IHA B IHB a IHa b IHb|p IHp|p IHp|A IHA x IHx y IHy|A IHA x IHx
    |A IHA x IHx P IHP hr IHhr y IHy e IHe| | | | | |P IHP ht IHt hf IHf b IHb
    |A IHA B IHB|A IHA B IHB a IHa|A IHA B IHB b IHb
    |A IHA B IHB P IHP hl IHl hr IHhr s IHs|a IHa|l j|l|l|a IHa b IHb
    |a IHa b IHb|a IHa x IHx y IHy|l|l|a IHa b IHb|a IHa] ;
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
  (* the unit type *)
  - split ; [no_typing|left ; constructor].
  (* its element *)
  - split ; [|no_wf].
    left ; exists tUnit ; now constructor.
  (* booleans *)
  - split ; [no_typing|left ; constructor].
  (* true *)
  - split ; [|no_wf].
    left ; exists tBool ; now constructor.
  (* false *)
  - split ; [|no_wf].
    left ; exists tBool ; now constructor.
  (* the eliminator of booleans *)
  - split ; [|no_wf].
    destruct (infer_red_is_dec Γ b tBool wΓ (fst (IHb Γ wΓ))) as [Hb|Hb].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHP _ (ctx_ext wΓ (wfTypeBool (Γ := Γ))))) as [HP|HP].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ ht P[tTrue..] wΓ (boolElim_true wΓ HP)
      (fst (IHt Γ wΓ))) as [Ht|Ht].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ hf P[tFalse..] wΓ (boolElim_false wΓ HP)
      (fst (IHf Γ wΓ))) as [Hf|Hf].
    + left ; exists P[b..] ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* binary sums *)
  - split ; [no_typing|].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros H ; inversion H ; subst ; eauto.
    destruct (snd (IHB Γ wΓ)) as [HB|HB].
    + left ; now constructor.
    + right ; intros H ; inversion H ; subst ; eauto.
  (* the left injection *)
  - split ; [|no_wf].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHB Γ wΓ)) as [HB|HB].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ a A wΓ (wf_sound wΓ HA) (fst (IHa Γ wΓ)))
      as [Ha|Ha].
    + left ; exists (tSum A B) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the right injection *)
  - split ; [|no_wf].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHB Γ wΓ)) as [HB|HB].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ b B wΓ (wf_sound wΓ HB) (fst (IHb Γ wΓ)))
      as [Hb|Hb].
    + left ; exists (tSum A B) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
  (* the eliminator of sums *)
  - split ; [|no_wf].
    destruct (snd (IHA Γ wΓ)) as [HA|HA].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHB Γ wΓ)) as [HB|HB].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (snd (IHP _ (sumElim_ctx wΓ HA HB))) as [HP|HP].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec (Γ,, A) hl P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑
      (ctx_ext wΓ HA) (sumElim_inl wΓ HA HB HP)
      (fst (IHl _ (ctx_ext wΓ HA)))) as [Hl|Hl].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec (Γ,, B) hr P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑
      (ctx_ext wΓ HB) (sumElim_inr wΓ HA HB HP)
      (fst (IHhr _ (ctx_ext wΓ HB)))) as [Hr|Hr].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (check_dec Γ s (tSum A B) wΓ (sum_ty wΓ HA HB)
      (fst (IHs Γ wΓ))) as [Hs|Hs].
    + left ; exists P[s..] ; now constructor.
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
  (* the code of the unit type *)
  - split ; [|no_wf].
    left ; exists (U l) ; now constructor.
  (* the code of booleans *)
  - split ; [|no_wf].
    left ; exists (U l) ; now constructor.
  (* the code of binary sums *)
  - split ; [|no_wf].
    destruct (infer_univ_dec Γ a wΓ (fst (IHa Γ wΓ))) as [[l Ha]|Ha].
    2: right ; intros T H ; inversion H ; subst ; eauto.
    destruct (infer_red_is_dec Γ b (U l) wΓ (fst (IHb Γ wΓ))) as [Hb|Hb].
    + left ; exists (U l) ; now constructor.
    + code_other a Ha.
  (* the lift of a code *)
  - split ; [|no_wf].
    destruct (infer_univ_dec Γ a wΓ (fst (IHa Γ wΓ))) as [[l Ha]|Ha].
    + left ; exists (U (S l)) ; now constructor.
    + right ; intros T H ; inversion H ; subst ; eauto.
Defined. (* computes: a decider, run by reduction *)
