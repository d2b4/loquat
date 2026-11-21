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
  ConvNeuBaseProperties SigIdConvNeuProperties SigIdRedTermProperties.

(** The properties of neutral conversion and of typed reduction of
    types and of terms that mention no term constructor are generic
    over the terms and come from LibLogRel.ConvNeuBaseProperties,
    LibLogRel.RedTypeProperties and LibLogRel.RedTermBaseProperties,
    which this file re-exports; the classes are named here for this
    system's terms, neutral terms and untyped reduction. Those of
    decoding are the class RedTypeElProperties below. The neutral
    conversion and the typed reduction of terms that mention term
    constructors but J, lifts, booleans and sums are those of the systems
    with one universe and come from LibLogRel.SigIdConvNeuProperties and
    LibLogRel.SigIdRedTermProperties, also re-exported; this file's
    classes ConvNeuLevelProperties and RedTermLevelProperties keep the
    rest. *)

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

Section GenericTyping.

  Context {Σ : Signature} `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class ConvNeuLevelProperties :=
  {
    convneu_IdElim {Γ A A' x x' P P' hr hr' y y' e e'} :
      (* Parameters well formed: required by declarative instance *)
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- e ~ e' : tId A x y] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]];
    convneu_boolElim {Γ P P' ht ht' hf hf' b b'} :
        [Γ ,, tBool |- P ≅ P'] ->
        [Γ |- ht ≅ ht' : P[tTrue..]] ->
        [Γ |- hf ≅ hf' : P[tFalse..]] ->
        [Γ |- b ~ b' : tBool] ->
        [Γ |- tBoolElim P ht hf b ~ tBoolElim P' ht' hf' b' : P[b..]] ;
    convneu_sumElim {Γ A A' B B' P P' hl hl' hr hr' s s'} :
      (* Parameters well formed: required by declarative instance *)
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ ,, tSum A B |- P ≅ P'] ->
      [Γ ,, A |- hl ≅ hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ ,, B |- hr ≅ hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ |- s ~ s' : tSum A B] ->
      [Γ |- tSumElim A B P hl hr s ~ tSumElim A' B' P' hl' hr' s' : P[s..]] ;
    convneu_lift {Γ l n n'} :
      [Γ |- n ~ n' : U l] ->
      [Γ |- cLift n ~ cLift n' : U (S l)] ;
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

  Class RedTypeElProperties :=
  {
    redty_el {Γ l a a'} :
      [ Γ |- a ⤳* a' : U l] -> [Γ |- tEl a ⤳* tEl a' ] ;
    redty_elU {Γ l j} :
      [|- Γ] -> j < l -> [Γ |- tEl (cU l j) ⤳* U j] ;
    redty_elNat {Γ l} :
      [|- Γ] -> [Γ |- tEl (cNat l) ⤳* tNat] ;
    redty_elEmpty {Γ l} :
      [|- Γ] -> [Γ |- tEl (cEmpty l) ⤳* tEmpty] ;
    redty_elProd {Γ l a b} :
      [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
      [Γ |- tEl (cProd a b) ⤳* tProd (tEl a) (tEl b)] ;
    redty_elSig {Γ l a b} :
      [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
      [Γ |- tEl (cSig a b) ⤳* tSig (tEl a) (tEl b)] ;
    redty_elId {Γ l a x y} :
      [Γ |- a : U l] -> [Γ |- x : tEl a] -> [Γ |- y : tEl a] ->
      [Γ |- tEl (cId a x y) ⤳* tId (tEl a) x y] ;
    redty_elUnit {Γ l} :
      [|- Γ] -> [Γ |- tEl (cUnit l) ⤳* tUnit] ;
    redty_elBool {Γ l} :
      [|- Γ] -> [Γ |- tEl (cBool l) ⤳* tBool] ;
    redty_elSum {Γ l a b} :
      [Γ |- a : U l] -> [Γ |- b : U l] ->
      [Γ |- tEl (cSum a b) ⤳* tSum (tEl a) (tEl b)] ;
    redty_elLift {Γ l n} :
      [Γ |- n : U l] -> whne n ->
      [Γ |- tEl (cLift n) ⤳* tEl n] ;
  }.

  Class RedTermLevelProperties :=
  {
    redtm_idElimRefl {Γ A x P hr y A' z} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr : P[tRefl A x .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- A'] ->
      [Γ |- z : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ y : A] ->
      [Γ |- x ≅ z : A] ->
      [Γ |- tIdElim A x P hr y (tRefl A' z) ⤳* hr : P[tRefl A' z .: y..]];
    redtm_idElim {Γ A x P hr y e e'} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr : P[tRefl A x .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- e ⤳* e' : tId A x y] ->
      [Γ |- tIdElim A x P hr y e ⤳* tIdElim A x P hr y e' : P[e .: y..]];
    redtm_boolElimTrue {Γ P ht hf} :
      [Γ ,, tBool |- P ] ->
      [Γ |- ht : P[tTrue..]] ->
      [Γ |- hf : P[tFalse..]] ->
      [Γ |- tBoolElim P ht hf tTrue ⤳* ht : P[tTrue..]] ;
    redtm_boolElimFalse {Γ P ht hf} :
      [Γ ,, tBool |- P ] ->
      [Γ |- ht : P[tTrue..]] ->
      [Γ |- hf : P[tFalse..]] ->
      [Γ |- tBoolElim P ht hf tFalse ⤳* hf : P[tFalse..]] ;
    redtm_boolElim {Γ P ht hf b b'} :
      [Γ ,, tBool |- P ] ->
      [Γ |- ht : P[tTrue..]] ->
      [Γ |- hf : P[tFalse..]] ->
      [Γ |- b ⤳* b' : tBool] ->
      [Γ |- tBoolElim P ht hf b ⤳* tBoolElim P ht hf b' : P[b..]] ;
    redtm_sumElimInl {Γ A B P hl hr A' B' a} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, tSum A B |- P] ->
      [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ |- A'] ->
      [Γ |- B'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ |- a : A] ->
      [Γ |- tSumElim A B P hl hr (tInl A' B' a) ⤳* hl[a..] : P[(tInl A' B' a)..]] ;
    redtm_sumElimInr {Γ A B P hl hr A' B' b} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, tSum A B |- P] ->
      [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ |- A'] ->
      [Γ |- B'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ |- b : B] ->
      [Γ |- tSumElim A B P hl hr (tInr A' B' b) ⤳* hr[b..] : P[(tInr A' B' b)..]] ;
    redtm_sumElim {Γ A B P hl hr s s'} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ ,, tSum A B |- P] ->
      [Γ ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ |- s ⤳* s' : tSum A B] ->
      [Γ |- tSumElim A B P hl hr s ⤳* tSumElim A B P hl hr s' : P[s..]] ;
    redtm_lift {Γ l a a'} :
      [Γ |- a ⤳* a' : U l] ->
      [Γ |- cLift a ⤳* cLift a' : U (S l)] ;
    redtm_liftU {Γ l j} :
      [|- Γ] -> j < l ->
      [Γ |- cLift (cU l j) ⤳* cU (S l) j : U (S l)] ;
    redtm_liftNat {Γ l} :
      [|- Γ] ->
      [Γ |- cLift (cNat l) ⤳* cNat (S l) : U (S l)] ;
    redtm_liftEmpty {Γ l} :
      [|- Γ] ->
      [Γ |- cLift (cEmpty l) ⤳* cEmpty (S l) : U (S l)] ;
    redtm_liftProd {Γ l a b} :
      [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
      [Γ |- cLift (cProd a b) ⤳* cProd (cLift a) (cLift b) : U (S l)] ;
    redtm_liftSig {Γ l a b} :
      [Γ |- a : U l] -> [Γ ,, tEl a |- b : U l] ->
      [Γ |- cLift (cSig a b) ⤳* cSig (cLift a) (cLift b) : U (S l)] ;
    redtm_liftId {Γ l a x y} :
      [Γ |- a : U l] -> [Γ |- x : tEl a] -> [Γ |- y : tEl a] ->
      [Γ |- cLift (cId a x y) ⤳* cId (cLift a) x y : U (S l)] ;
    redtm_liftUnit {Γ l} :
      [|- Γ] ->
      [Γ |- cLift (cUnit l) ⤳* cUnit (S l) : U (S l)] ;
    redtm_liftBool {Γ l} :
      [|- Γ] ->
      [Γ |- cLift (cBool l) ⤳* cBool (S l) : U (S l)] ;
    redtm_liftSum {Γ l a b} :
      [Γ |- a : U l] -> [Γ |- b : U l] ->
      [Γ |- cLift (cSum a b) ⤳* cSum (cLift a) (cLift b) : U (S l)] ;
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
  wfty_sum_prop :: WfTypeSumProperties (ta := ta) ;
  typ_base_prop :: TypingBaseProperties ta ;
  typ_prop :: TypingProperties ta ;
  typ_level_prop :: TypingLevelProperties ta ;
  typ_sum_prop :: TypingSumProperties (ta := ta) ;
  convty_base_prop :: ConvTypeBaseProperties ta ;
  convty_prop :: ConvTypeProperties ta ;
  convty_level_prop :: ConvTypeLevelProperties ta ;
  convty_sum_prop :: ConvTypeSumProperties (ta := ta) ;
  convtm_base_prop :: ConvTermBaseProperties ta ;
  convtm_prop :: ConvTermProperties ta ;
  convtm_level_prop :: ConvTermLevelProperties ta ;
  convtm_sum_prop :: ConvTermSumProperties (ta := ta) ;
  convne_base_prop :: ConvNeuBaseProperties ta ;
  convne_prop :: ConvNeuProperties ta ;
  convne_level_prop :: ConvNeuLevelProperties ;
  redty_prop :: RedTypeProperties ta ;
  redty_el_prop :: RedTypeElProperties ;
  redtm_base_prop :: RedTermBaseProperties ta ;
  redtm_prop :: RedTermProperties ta ;
  redtm_level_prop :: RedTermLevelProperties ;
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
