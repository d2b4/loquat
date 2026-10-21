(** Soundness of the algorithmic typing of D5 for declarative typing:
    in a well-formed context, an algorithmically well-formed type is
    well-formed, an inferred type types its term and is convertible to
    any other type of it, and a checked term has the type it is checked
    against. D5's boundaries and subject reduction are [inhabited]
    statements, so these are too.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/Bundled.v at commit 9ca549d, from the
    corollary BundledTypingInduction to the end, as adapted for D2 in
    MLTTSigmaId.Algorithmic.TypingSoundness. The proof is one induction
    with [Prop] conclusions instead of D2's invariants, and uniqueness
    of inferred types comes from uniqueness of types. The cases of
    universes, decodings, codes and lifts are written here.

    The file is D3's MLTTUniverses.Algorithmic.TypingSoundness, with
    the cases of unit, booleans, sums and their codes added.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.SubstitutionConv,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.SubjectReductionSteps,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.TypeUniqueness,
    MLTTTarget.Algorithmic.ConvSoundness.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries Substitution SubstitutionConv Boundary
  SubjectReductionSteps Stability ConvCtx TypeUniqueness.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness.

Import DeclarativeTypingData AlgorithmicTypedConvData AlgorithmicTypingData.

(** ** Soundness of algorithmic typing *)

(** The soundness theorems hold for any conversion that is sound for
    declarative conversion between well-formed types. *)

Section TypingSoundness.
  Context `{ta : tag} `{conv : ConvType ta}.
  Hypothesis conv_sound : forall Γ A A', [Γ |-[de] A] -> [Γ |-[de] A'] ->
    [Γ |-[ta] A ≅ A'] -> inhabited ([Γ |-[de] A ≅ A']).

  Let PTy (Γ : context) (A : term) :=
    [|-[de] Γ] -> inhabited ([Γ |-[de] A]).
  Let PInf (Γ : context) (A t : term) :=
    [|-[de] Γ] -> inhabited ([Γ |-[de] t : A]).
  Let PCheck (Γ : context) (A t : term) :=
    [Γ |-[de] A] -> inhabited ([Γ |-[de] t : A]).

  Theorem algo_typing_sound_generic :
    AlgoTypingInductionConcl PTy PInf PInf PCheck.
  Proof.
    subst PTy PInf PCheck.
    apply AlgoTypingInduction.
    all: try solve [intros; constructor; now econstructor].
    (** Types *)
    - intros * _ IHA _ IHB wΓ.
      destruct (IHA wΓ) as [hA], (IHB (concons wΓ hA)) as [hB].
      constructor; now constructor.
    - intros * _ IHA _ IHB wΓ.
      destruct (IHA wΓ) as [hA], (IHB (concons wΓ hA)) as [hB].
      constructor; now constructor.
    - intros * _ IHA _ IHx _ IHy wΓ.
      destruct (IHA wΓ) as [hA]; destruct (IHx hA) as [hx], (IHy hA) as [hy].
      constructor; now constructor.
    - intros * _ IHA _ IHB wΓ.
      destruct (IHA wΓ) as [hA], (IHB wΓ) as [hB].
      constructor; now constructor.
    - intros * _ IH wΓ; destruct (IH wΓ) as [h]; constructor; now econstructor.
    (** Inference *)
    - intros * _ IHA _ IHt wΓ.
      destruct (IHA wΓ) as [hA], (IHt (concons wΓ hA)) as [ht].
      constructor; now constructor.
    - intros * _ IHf _ IHa wΓ.
      destruct (IHf wΓ) as [hf].
      destruct (boundary_tm hf) as [[hA _]%prod_ty_inv].
      destruct (IHa hA) as [ha].
      constructor; now econstructor.
    - intros * _ IH wΓ; destruct (IH wΓ) as [h]; constructor; now econstructor.
    - intros * _ IHn _ IHP _ IHz _ IHs wΓ.
      assert (hN : [Γ |-[de] tNat]) by now econstructor.
      destruct (IHn wΓ) as [hn], (IHP (concons wΓ hN)) as [hP].
      destruct (IHz (fst (typing_subst1 _ _ _ (wfTermZero wΓ)) _ hP)) as [hz'].
      destruct (IHs (elimSuccHypTy_ty _ _ wΓ hP)) as [hs'].
      constructor; now econstructor.
    - intros * _ IHe _ IHP wΓ.
      assert (hE : [Γ |-[de] tEmpty]) by now econstructor.
      destruct (IHe wΓ) as [he], (IHP (concons wΓ hE)) as [hP].
      constructor; now econstructor.
    - intros * _ IHA _ IHB _ IHa _ IHb wΓ.
      destruct (IHA wΓ) as [hA], (IHB (concons wΓ hA)) as [hB].
      destruct (IHa hA) as [ha].
      destruct (IHb (fst (typing_subst1 _ _ _ ha) _ hB)) as [hb].
      constructor; now econstructor.
    - intros * _ IH wΓ; destruct (IH wΓ) as [h]; constructor; now econstructor.
    - intros * _ IH wΓ; destruct (IH wΓ) as [h]; constructor; now econstructor.
    - intros * _ IHA _ IHx wΓ.
      destruct (IHA wΓ) as [hA]; destruct (IHx hA) as [hx].
      constructor; now econstructor.
    - (* J: the motive's context and the type of the branch at [tRefl]
         are well-formed. *)
      intros * _ IHA _ IHx _ IHP _ IHr _ IHy _ IHe wΓ.
      destruct (IHA wΓ) as [hA]; destruct (IHx hA) as [hx], (IHy hA) as [hy].
      destruct (idElimMotiveCtxConv (ctx_refl Γ wΓ) (TypeRefl hA) (TermRefl hx))
        as [cΓ].
      destruct (conv_ctx_wf cΓ) as [[wΓ' _]].
      destruct (IHP wΓ') as [hP].
      pose proof (hs := idElim_conv_subst wΓ (TermRefl hx)
        (TermRefl (wfTermRefl hA hx))).
      destruct (fst (typing_subst_conv wΓ hs) _ hP) as [cPr].
      destruct (boundary_ty_conv_l cPr) as [hPr].
      destruct (IHr hPr) as [hr'].
      destruct (IHe (wftTypeId hA hx hy)) as [he].
      constructor; now econstructor.
    - intros * _ IHb _ IHP _ IHt _ IHf wΓ.
      assert (hB : [Γ |-[de] tBool]) by now econstructor.
      destruct (IHb wΓ) as [hb], (IHP (concons wΓ hB)) as [hP].
      destruct (IHt (fst (typing_subst1 _ _ _ (wfTermTrue wΓ)) _ hP)) as [ht0].
      destruct (IHf (fst (typing_subst1 _ _ _ (wfTermFalse wΓ)) _ hP)) as [hf0].
      constructor; now econstructor.
    - intros * _ IHA _ IHB _ IHa wΓ.
      destruct (IHA wΓ) as [hA], (IHB wΓ) as [hB], (IHa hA) as [ha].
      constructor; now econstructor.
    - intros * _ IHA _ IHB _ IHb wΓ.
      destruct (IHA wΓ) as [hA], (IHB wΓ) as [hB], (IHb hB) as [hb].
      constructor; now econstructor.
    - (* The eliminator of sums: the types of the branches are
         well-formed. *)
      intros * _ IHA _ IHB _ IHP _ IHl _ IHr _ IHs wΓ.
      destruct (IHA wΓ) as [hA], (IHB wΓ) as [hB].
      assert (hS : [Γ |-[de] tSum A B]) by now constructor.
      destruct (IHP (concons wΓ hS)) as [hP].
      destruct (fst (typing_subst_conv (concons wΓ hA)
        (sumElim_inl_conv_subst hA hB (TypeRefl hA) (TypeRefl hB))) _ hP) as [cl].
      destruct (fst (typing_subst_conv (concons wΓ hB)
        (sumElim_inr_conv_subst hA hB (TypeRefl hA) (TypeRefl hB))) _ hP) as [cr].
      destruct (boundary_ty_conv_l cl) as [hPl], (boundary_ty_conv_l cr) as [hPr].
      destruct (IHl hPl) as [hl0], (IHr hPr) as [hr0], (IHs hS) as [hs0].
      constructor; now econstructor.
    (** Codes *)
    - intros * _ IHa _ IHb wΓ.
      destruct (IHa wΓ) as [ha].
      assert (hel : [Γ |-[de] tEl a]) by now econstructor.
      destruct (IHb (concons wΓ hel)) as [hb].
      constructor; now econstructor.
    - intros * _ IHa _ IHb wΓ.
      destruct (IHa wΓ) as [ha].
      assert (hel : [Γ |-[de] tEl a]) by now econstructor.
      destruct (IHb (concons wΓ hel)) as [hb].
      constructor; now econstructor.
    - intros * _ IHa _ IHx _ IHy wΓ.
      destruct (IHa wΓ) as [ha].
      assert (hel : [Γ |-[de] tEl a]) by now econstructor.
      destruct (IHx hel) as [hx], (IHy hel) as [hy].
      constructor; now econstructor.
    - intros * _ IHa _ IHb wΓ.
      destruct (IHa wΓ) as [ha], (IHb wΓ) as [hb].
      constructor; now econstructor.
    - intros * _ IH wΓ; destruct (IH wΓ) as [h]; constructor; now econstructor.
    (** Reduced inference and checking *)
    - intros * _ IH r _ wΓ.
      destruct (IH wΓ) as [ht].
      destruct (boundary_tm ht) as [hA].
      destruct (subject_reduction_type hA r) as [cA%RedConvTyC].
      constructor; exact (wfTermConv ht cA).
    - intros * _ IH c hA'.
      destruct (IH (boundary_ty_ctx hA')) as [ht].
      destruct (boundary_tm ht) as [hA].
      destruct (conv_sound _ _ _ hA hA' c) as [cA].
      constructor; exact (wfTermConv ht cA).
  Qed.

  (** An inferred type is convertible to every type of its term. *)
  Theorem algo_infer_unique Γ A T t :
    [|-[de] Γ] -> [Γ |-[de] t : T] ->
    ([Γ |-[ta] t ▹ A] -> inhabited ([Γ |-[de] A ≅ T])) ×
    ([Γ |-[ta] t ▹h A] -> inhabited ([Γ |-[de] A ≅ T])).
  Proof.
    intros wΓ ht; split; intros hal.
    1: destruct (fst (snd algo_typing_sound_generic) _ _ _ hal wΓ) as [ht'].
    2: destruct (fst (snd (snd algo_typing_sound_generic)) _ _ _ hal wΓ)
      as [ht'].
    all: exact (type_uniq ht' ht).
  Qed.

  Corollary algo_context_sound Γ : [|-[ta] Γ] -> inhabited ([|-[de] Γ]).
  Proof.
    induction 1 as [|Γ A _ [wΓ] hA]; [now do 2 constructor|].
    destruct (fst algo_typing_sound_generic _ _ hA wΓ) as [hA'].
    constructor; now constructor.
  Qed.

End TypingSoundness.

(** With the typed algorithmic conversion, which is sound. *)

Definition algo_typing_sound :=
  algo_typing_sound_generic (ta := al) algo_conv_sound_ty.

Corollary inf_conv_decl Γ t A A' :
  [Γ |-[al] t ▹ A] -> [Γ |-[de] A ≅ A'] -> inhabited ([Γ |-[de] t : A']).
Proof.
  intros ht c.
  destruct (fst (snd algo_typing_sound) _ _ _ ht (boundary_ty_conv_ctx c))
    as [ht'].
  constructor; exact (wfTermConv ht' c).
Qed.
