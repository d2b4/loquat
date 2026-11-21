(** The properties a typing instance of D5-Ind must have for the
    logical relation, second part: neutral conversion and typed
    reduction, and the class that bundles them all: D5's
    (MLTTTarget/GenericTypingBundle.v), at this system's terms, with
    the neutral conversion of a family's eliminator and its reduction
    along its scrutinee, and with the families' rules and their
    congruences over the signature in the bundle.

    Source: Adapted from D5's GenericTypingBundle.v, itself adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file theories/GenericTyping.v
    at commit 9ca549d. The eliminator's neutral conversion and
    reduction, after D5's of the booleans, are written here.

    System: MLTTTarget_Ind. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import GenericTyping GenericTypingProperties.
From Loquat.MLTTTarget.Families Require Import Schema.
From Loquat.LibLogRel Require Export RedTypeProperties RedTermBaseProperties
  ConvNeuBaseProperties SigIdConvNeuProperties SigIdRedTermProperties
  LevelRedProperties SumRedProperties.

(** The properties of neutral conversion and of typed reduction of
    types and of terms that mention no term constructor are generic
    over the terms and come from LibLogRel.ConvNeuBaseProperties,
    LibLogRel.RedTypeProperties and LibLogRel.RedTermBaseProperties,
    which this file re-exports; the classes are named here for this
    system's terms, neutral terms and untyped reduction. The neutral
    conversion and the typed reduction of terms that mention term
    constructors but J, lifts, booleans and sums are those of the systems
    with one universe and come from LibLogRel.SigIdConvNeuProperties and
    LibLogRel.SigIdRedTermProperties, also re-exported; the others
    are named below. *)

Notation RedTypeProperties ta :=
  (Loquat.LibLogRel.RedTypeProperties.RedTypeProperties
    (term := term) (red := RedClosureAlg) (ta := ta)).
Notation ConvNeuBaseProperties ta :=
  (Loquat.LibLogRel.ConvNeuBaseProperties.ConvNeuBaseProperties
    (term := term) (whne := whne) (ta := ta)).
Notation RedTermBaseProperties ta :=
  (Loquat.LibLogRel.RedTermBaseProperties.RedTermBaseProperties
    (term := term) (red := RedClosureAlg) (ta := ta)).

Notation ConvNeuProperties ta :=
  (Loquat.LibLogRel.SigIdConvNeuProperties.ConvNeuProperties
    (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)).
Notation RedTermProperties ta :=
  (Loquat.LibLogRel.SigIdRedTermProperties.RedTermProperties
    (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)).

(** The neutral conversion of J and of lifts, and the typed reduction
    of decodings, of J and of lifts, are those of the systems whose
    universes are a hierarchy of codes and come from
    LibLogRel.LevelRedProperties, and those of the unit type, booleans
    and sums from LibLogRel.SumRedProperties, both re-exported; the
    classes are named here for this system's terms. *)

Notation ConvNeuLevelProperties ta :=
  (Loquat.LibLogRel.LevelRedProperties.ConvNeuLevelProperties (term := term) (ta := ta)).
Notation RedTypeElProperties ta :=
  (Loquat.LibLogRel.LevelRedProperties.RedTypeElProperties
    (term := term) (whne := whne) (ta := ta)).
Notation RedTermLevelProperties ta :=
  (Loquat.LibLogRel.LevelRedProperties.RedTermLevelProperties (term := term) (ta := ta)).
Notation ConvNeuSumProperties ta :=
  (Loquat.LibLogRel.SumRedProperties.ConvNeuSumProperties (term := term) (ta := ta)).
Notation RedTypeElSumProperties ta :=
  (Loquat.LibLogRel.SumRedProperties.RedTypeElSumProperties (term := term) (ta := ta)).
Notation RedTermSumProperties ta :=
  (Loquat.LibLogRel.SumRedProperties.RedTermSumProperties (term := term) (ta := ta)).

(** The neutral conversion of a family's eliminator and its reduction
    along its scrutinee are this system's own. *)

Section GenericTyping.

  Context {Σ : Signature} `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class ConvNeuElimProperties :=
  {
    convneu_elim {Γ d D l ps ps' P P' bs bs' ixs ixs' t t'} :
      nth_error Σ d = Some D ->
      tele_conv Γ nil ps ps' (d_pars D) ->
      [Γ |- P ≅ P' : motive_ty d D ps l] ->
      length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
      (forall k c, nth_error (d_ctors D) k = Some c ->
        [Γ |- nth k bs fam_dflt ≅ nth k bs' fam_dflt : branch_ty d D ps P k c]) ->
      tele_conv Γ nil ixs ixs' (inst_tele ps (d_idx D)) ->
      [Γ |- t ~ t' : tInd d ps ixs] ->
      [Γ |- tElim d ps P bs ixs t ~ tElim d ps' P' bs' ixs' t' : motive_at P ixs t] ;
  }.

  Class RedTermElimProperties :=
  {
    redtm_elim {Γ d D l ps P bs ixs t t'} :
      nth_error Σ d = Some D ->
      tele_ty Γ nil ps (d_pars D) ->
      [Γ |- P : motive_ty d D ps l] ->
      length bs = length (d_ctors D) ->
      (forall k c, nth_error (d_ctors D) k = Some c ->
        [Γ |- nth k bs fam_dflt : branch_ty d D ps P k c]) ->
      tele_ty Γ nil ixs (inst_tele ps (d_idx D)) ->
      [Γ |- t ⤳* t' : tInd d ps ixs] ->
      [Γ |- tElim d ps P bs ixs t ⤳* tElim d ps P bs ixs t' : motive_at P ixs t] ;
  }.

End GenericTyping.

(** This class bundles together the various predicate and relations, and their
properties all together. Most of the logical relation is constructed over an
abstract instance of this class. *)

Class GenericTypingProperties {Σ : Signature} `(ta : tag)
  `(WfContext ta) `(WfType ta) `(Typing ta)
  `(ConvType ta) `(ConvTerm ta) `(ConvNeuConv ta)
  `(RedType ta) `(RedTerm ta)
:=
{
  wfc_prop :: WfContextProperties ;
  wfty_base_prop :: WfTypeBaseProperties ta ;
  wfty_prop :: WfTypeProperties ta ;
  wfty_level_prop :: WfTypeLevelProperties ta ;
  wfty_sum_prop :: WfTypeSumProperties ta ;
  typ_base_prop :: TypingBaseProperties ta ;
  typ_prop :: TypingProperties ta ;
  typ_level_prop :: TypingLevelProperties ta ;
  typ_sum_prop :: TypingSumProperties ta ;
  convty_base_prop :: ConvTypeBaseProperties ta ;
  convty_prop :: ConvTypeProperties ta ;
  convty_level_prop :: ConvTypeLevelProperties ta ;
  convty_sum_prop :: ConvTypeSumProperties ta ;
  convtm_base_prop :: ConvTermBaseProperties ta ;
  convtm_prop :: ConvTermProperties ta ;
  convtm_level_prop :: ConvTermLevelProperties ta ;
  convtm_sum_prop :: ConvTermSumProperties ta ;
  convne_base_prop :: ConvNeuBaseProperties ta ;
  convne_prop :: ConvNeuProperties ta ;
  convne_level_prop :: ConvNeuLevelProperties ta ;
  convne_sum_prop :: ConvNeuSumProperties ta ;
  convne_elim_prop :: ConvNeuElimProperties ;
  redty_prop :: RedTypeProperties ta ;
  redty_el_prop :: RedTypeElProperties ta ;
  redty_el_sum_prop :: RedTypeElSumProperties ta ;
  redtm_base_prop :: RedTermBaseProperties ta ;
  redtm_prop :: RedTermProperties ta ;
  redtm_level_prop :: RedTermLevelProperties ta ;
  redtm_sum_prop :: RedTermSumProperties ta ;
  redtm_elim_prop :: RedTermElimProperties ;
  fam_rules_prop :: FamilyRules ta Σ ;
  fam_cong_prop :: FamilyCongruence ta Σ ;
}.

(** Hints for gen_typing *)
(* Priority 2 *)
#[export] Hint Resolve wft_wk wft_U wft_nat wft_empty wft_unit wft_bool wft_sum | 2 : gen_typing.
#[export] Hint Resolve ty_wk ty_cU ty_cNat ty_cEmpty ty_cProd ty_cSig ty_cId ty_cLift ty_tt ty_true ty_false ty_boolElim ty_inl ty_inr ty_sumElim ty_cUnit ty_cBool ty_cSum | 2 : gen_typing.
#[export] Hint Resolve convty_wk convty_uni convty_nat convty_empty convty_unit convty_bool convty_sum | 2 : gen_typing.
#[export] Hint Resolve convtm_wk convtm_cU convtm_cNat convtm_cEmpty convtm_cProd convtm_cSig convtm_cId convtm_eta_unit convtm_true convtm_false convtm_inl convtm_inr convtm_cUnit convtm_cBool convtm_cSum | 2 : gen_typing.
#[export] Hint Resolve convneu_wk convneu_IdElim convneu_lift convneu_boolElim convneu_sumElim convneu_elim | 2 : gen_typing.
#[export] Hint Resolve redty_ty_src redtm_ty_src | 2 : gen_typing.
(* The fields that mention a term former taken by instance resolution
   are hints under a pattern: as a hint to resolve, the conclusion
   [Γ |- Prod A B] of wft_prod would match any application. *)
#[export] Hint Extern 2 [ _ |- tRel _ : _ ] => simple eapply ty_var : gen_typing.
#[export] Hint Extern 2 [ _ |- tLambda _ _ : _ ] => simple eapply ty_lam : gen_typing.
#[export] Hint Extern 2 [ _ |- tApp _ _ : _ ] => simple eapply ty_app : gen_typing.
#[export] Hint Extern 2 [ _ |- tZero : _ ] => simple eapply ty_zero : gen_typing.
#[export] Hint Extern 2 [ _ |- tSucc _ : _ ] => simple eapply ty_succ : gen_typing.
#[export] Hint Extern 2 [ _ |- tNatElim _ _ _ _ : _ ] =>
  simple eapply ty_natElim : gen_typing.
#[export] Hint Extern 2 [ _ |- tEmptyElim _ _ : _ ] =>
  simple eapply ty_emptyElim : gen_typing.
#[export] Hint Extern 2 [ _ |- tPair _ _ _ _ : _ ] => simple eapply ty_pair : gen_typing.
#[export] Hint Extern 2 [ _ |- tFst _ : _ ] => simple eapply ty_fst : gen_typing.
#[export] Hint Extern 2 [ _ |- tSnd _ : _ ] => simple eapply ty_snd : gen_typing.
#[export] Hint Extern 2 [ _ |- tRefl _ _ : _ ] => simple eapply ty_refl : gen_typing.
#[export] Hint Extern 2 [ _ |- tIdElim _ _ _ _ _ _ : _ ] =>
  simple eapply ty_IdElim : gen_typing.
#[export] Hint Extern 2 [ _ |- tRel _ ~ _ : _ ] =>
  simple eapply convneu_var : gen_typing.
#[export] Hint Extern 2 [ _ |- tApp _ _ ~ _ : _ ] =>
  simple eapply convneu_app : gen_typing.
#[export] Hint Extern 2 [ _ |- tNatElim _ _ _ _ ~ _ : _ ] =>
  simple eapply convneu_natElim : gen_typing.
#[export] Hint Extern 2 [ _ |- tEmptyElim _ _ ~ _ : _ ] =>
  simple eapply convneu_emptyElim : gen_typing.
#[export] Hint Extern 2 [ _ |- tFst _ ~ _ : _ ] =>
  simple eapply convneu_fst : gen_typing.
#[export] Hint Extern 2 [ _ |- tSnd _ ~ _ : _ ] =>
  simple eapply convneu_snd : gen_typing.
#[export] Hint Extern 2 [ _ |- tProd _ _ ] => simple eapply wft_prod : gen_typing.
#[export] Hint Extern 2 [ _ |- tSig _ _ ] => simple eapply wft_sig : gen_typing.
#[export] Hint Extern 2 [ _ |- tId _ _ _ ] => simple eapply wft_Id : gen_typing.
#[export] Hint Extern 2 [ _ |- tProd _ _ ≅ tProd _ _ ] =>
  simple eapply convty_prod : gen_typing.
#[export] Hint Extern 2 [ _ |- tSig _ _ ≅ tSig _ _ ] =>
  simple eapply convty_sig : gen_typing.
#[export] Hint Extern 2 [ _ |- tId _ _ _ ≅ tId _ _ _ ] =>
  simple eapply convty_Id : gen_typing.
#[export] Hint Extern 2 [ _ |- _ ≅ _ : tProd _ _ ] =>
  simple eapply convtm_eta : gen_typing.
#[export] Hint Extern 2 [ _ |- tZero ≅ tZero : _ ] =>
  simple eapply convtm_zero : gen_typing.
#[export] Hint Extern 2 [ _ |- tSucc _ ≅ tSucc _ : _ ] =>
  simple eapply convtm_succ : gen_typing.
#[export] Hint Extern 2 [ _ |- _ ≅ _ : tSig _ _ ] =>
  simple eapply convtm_eta_sig : gen_typing.
#[export] Hint Extern 2 [ _ |- tRefl _ _ ≅ tRefl _ _ : _ ] =>
  simple eapply convtm_refl : gen_typing.
(* Priority 4 *)
#[export] Hint Resolve wft_el convty_el convtm_convneu | 4 : gen_typing.
(* Priority 6 *)
#[export] Hint Resolve ty_conv ty_exp convty_exp convtm_exp convtm_conv convneu_conv redtm_conv | 6 : gen_typing.
