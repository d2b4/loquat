(** The properties a typing instance of D2-W must have for the
    logical relation, second part: neutral conversion and typed
    reduction, and the class that bundles them all. The properties of
    typed reduction of types, and those of neutral conversion and typed
    reduction of terms that mention no term constructor, are generic
    over the terms and come from LibLogRel.RedTypeProperties,
    LibLogRel.ConvNeuBaseProperties and LibLogRel.RedTermBaseProperties,
    which this file re-exports. The properties of neutral conversion
    that mention term constructors, but for J, are generic over the
    terms and come from LibLogRel.SigIdConvNeuProperties, which this
    file also re-exports; the neutral conversion of J is the class
    ConvNeuIdElimProperties here.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d. J's reductions are removed,
    J's neutral conversion compares its last argument by conversion, and the
    neutral conversion of tIdElimComp is written here, with the field of
    the bundle for the typing of tIdElimComp.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.GenericTyping, MLTTSigmaId_WeakJ.GenericTypingProperties,
    MLTTSigmaId_WeakJ.Syntax.All, LibLogRel.RedTypeProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.ConvNeuBaseProperties,
    LibLogRel.SigIdConvNeuProperties,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericTyping GenericTypingProperties.
From Loquat.LibLogRel Require Export RedTypeProperties RedTermBaseProperties
  ConvNeuBaseProperties SigIdConvNeuProperties.

(** The properties of typed reduction of types, and those of neutral
    conversion and typed reduction of terms that mention no term
    constructor, are generic over the terms and come from
    LibLogRel.RedTypeProperties, LibLogRel.ConvNeuBaseProperties and
    LibLogRel.RedTermBaseProperties, which this file re-exports; the
    classes are named here for this system's terms, neutral terms,
    universe and untyped reduction. *)

Notation RedTypeProperties ta :=
  (Loquat.LibLogRel.RedTypeProperties.RedTypeProperties
    (term := term) (U := U) (red := RedClosureAlg) (ta := ta)).
Notation ConvNeuBaseProperties ta :=
  (Loquat.LibLogRel.ConvNeuBaseProperties.ConvNeuBaseProperties
    (term := term) (whne := whne) (ta := ta)).
Notation RedTermBaseProperties ta :=
  (Loquat.LibLogRel.RedTermBaseProperties.RedTermBaseProperties
    (term := term) (red := RedClosureAlg) (ta := ta)).
Notation ConvNeuProperties ta :=
  (Loquat.LibLogRel.SigIdConvNeuProperties.ConvNeuProperties
    (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)).

Section GenericTyping.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class ConvNeuIdElimProperties :=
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
      [Γ |- e ≅ e' : tId A x y] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]];
    convneu_IdElimComp {Γ A A' x x' P P' hr hr'} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
      [Γ |- tIdElimComp A x P hr ~ tIdElimComp A' x' P' hr' :
        tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr];
  }.

  Class RedTermProperties :=
  {
    redtm_beta {Γ A B t u} :
      [ Γ |- A ] ->
      [ Γ ,, A |- t : B ] ->
      [ Γ |- u : A ] ->
      [ Γ |- tApp (tLambda A t) u ⤳* t[u..] : B[u..] ] ;
    redtm_natElimZero {Γ P hz hs} :
        [Γ ,, tNat |- P ] ->
        [Γ |- hz : P[tZero..]] ->
        [Γ |- hs : elimSuccHypTy P] ->
        [Γ |- tNatElim P hz hs tZero ⤳* hz : P[tZero..]] ;
    redtm_natElimSucc {Γ P hz hs n} :
        [Γ ,, tNat |- P ] ->
        [Γ |- hz : P[tZero..]] ->
        [Γ |- hs : elimSuccHypTy P] ->
        [Γ |- n : tNat] ->
        [Γ |- tNatElim P hz hs (tSucc n) ⤳* tApp (tApp hs n) (tNatElim P hz hs n) : P[(tSucc n)..]] ;
    redtm_app {Γ A B f f' t} :
      [ Γ |- f ⤳* f' : tProd A B ] ->
      [ Γ |- t : A ] ->
      [ Γ |- tApp f t ⤳* tApp f' t : B[t..] ];
    redtm_natelim {Γ P hz hs n n'} :
      [ Γ,, tNat |- P ] ->
      [ Γ |- hz : P[tZero..] ] ->
      [ Γ |- hs : elimSuccHypTy P ] ->
      [ Γ |- n ⤳* n' : tNat ] ->
      [ Γ |- tNatElim P hz hs n ⤳* tNatElim P hz hs n' : P[n..] ];
    redtm_emptyelim {Γ P n n'} :
      [ Γ,, tEmpty |- P ] ->
      [ Γ |- n ⤳* n' : tEmpty ] ->
      [ Γ |- tEmptyElim P n ⤳* tEmptyElim P n' : P[n..] ];
    redtm_fst_beta {Γ A B a b} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- tFst (tPair A B a b) ⤳* a : A] ;
    redtm_fst {Γ A B p p'} :
      [Γ |- p ⤳* p' : tSig A B] ->
      [Γ |- tFst p ⤳* tFst p' : A] ;
    redtm_snd_beta {Γ A B a b} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- tSnd (tPair A B a b) ⤳* b : B[(tFst (tPair A B a b))..]] ;
    redtm_snd {Γ A B p p'} :
      [Γ |- p ⤳* p' : tSig A B] ->
      [Γ |- tSnd p ⤳* tSnd p' : B[(tFst p)..]] ;
  }.

End GenericTyping.

(** This class bundles together the various predicate and relations, and their
properties all together. Most of the logical relation is constructed over an
abstract instance of this class. *)

Class GenericTypingProperties `(ta : tag)
  `(WfContext ta) `(WfType ta) `(Typing ta)
  `(ConvType ta) `(ConvTerm ta) `(ConvNeuConv ta)
  `(RedType ta) `(RedTerm ta)
:=
{
  wfc_prop :: WfContextProperties ;
  wfty_base_prop :: WfTypeBaseProperties ta ;
  wfty_prop :: WfTypeProperties ta ;
  typ_base_prop :: TypingBaseProperties ta ;
  typ_prop :: TypingProperties ta ;
  typ_comp_prop :: TypingIdElimCompProperties ;
  convty_base_prop :: ConvTypeBaseProperties ta ;
  convty_prop :: ConvTypeProperties ta ;
  convtm_base_prop :: ConvTermBaseProperties ta ;
  convtm_prop :: ConvTermProperties ta ;
  convne_base_prop :: ConvNeuBaseProperties ta ;
  convne_prop :: ConvNeuProperties ta ;
  convne_id_prop :: ConvNeuIdElimProperties ;
  redty_prop :: RedTypeProperties ta ;
  redtm_base_prop :: RedTermBaseProperties ta ;
  redtm_prop :: RedTermProperties ;
}.

(** Hints for gen_typing *)
(* Priority 2 *)
#[export] Hint Resolve wft_wk wft_U | 2 : gen_typing.
#[export] Hint Resolve ty_wk ty_IdElimComp | 2 : gen_typing.
#[export] Hint Resolve convty_wk convty_uni | 2 : gen_typing.
#[export] Hint Resolve convtm_wk | 2 : gen_typing.
#[export] Hint Resolve convneu_wk convneu_IdElim convneu_IdElimComp | 2 : gen_typing.
#[export] Hint Resolve redty_ty_src redtm_ty_src | 2 : gen_typing.
(* The fields that mention a term former taken by instance resolution
   are hints under a pattern: as a hint to resolve, the conclusion
   [Γ |- Prod A B] of wft_prod would match any application. *)
#[export] Hint Extern 2 [ _ |- tRel _ : _ ] => simple eapply ty_var : gen_typing.
#[export] Hint Extern 2 [ _ |- tProd _ _ : _ ] => simple eapply ty_prod : gen_typing.
#[export] Hint Extern 2 [ _ |- tLambda _ _ : _ ] => simple eapply ty_lam : gen_typing.
#[export] Hint Extern 2 [ _ |- tApp _ _ : _ ] => simple eapply ty_app : gen_typing.
#[export] Hint Extern 2 [ _ |- tNat : _ ] => simple eapply ty_nat : gen_typing.
#[export] Hint Extern 2 [ _ |- tEmpty : _ ] => simple eapply ty_empty : gen_typing.
#[export] Hint Extern 2 [ _ |- tZero : _ ] => simple eapply ty_zero : gen_typing.
#[export] Hint Extern 2 [ _ |- tSucc _ : _ ] => simple eapply ty_succ : gen_typing.
#[export] Hint Extern 2 [ _ |- tNatElim _ _ _ _ : _ ] =>
  simple eapply ty_natElim : gen_typing.
#[export] Hint Extern 2 [ _ |- tEmptyElim _ _ : _ ] =>
  simple eapply ty_emptyElim : gen_typing.
#[export] Hint Extern 2 [ _ |- tSig _ _ : _ ] => simple eapply ty_sig : gen_typing.
#[export] Hint Extern 2 [ _ |- tPair _ _ _ _ : _ ] => simple eapply ty_pair : gen_typing.
#[export] Hint Extern 2 [ _ |- tFst _ : _ ] => simple eapply ty_fst : gen_typing.
#[export] Hint Extern 2 [ _ |- tSnd _ : _ ] => simple eapply ty_snd : gen_typing.
#[export] Hint Extern 2 [ _ |- tId _ _ _ : _ ] => simple eapply ty_Id : gen_typing.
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
#[export] Hint Extern 2 [ _ |- tProd _ _ ≅ tProd _ _ : _ ] =>
  simple eapply convtm_prod : gen_typing.
#[export] Hint Extern 2 [ _ |- tSig _ _ ≅ tSig _ _ : _ ] =>
  simple eapply convtm_sig : gen_typing.
#[export] Hint Extern 2 [ _ |- _ ≅ _ : tProd _ _ ] =>
  simple eapply convtm_eta : gen_typing.
#[export] Hint Extern 2 [ _ |- tNat ≅ tNat : _ ] =>
  simple eapply convtm_nat : gen_typing.
#[export] Hint Extern 2 [ _ |- tEmpty ≅ tEmpty : _ ] =>
  simple eapply convtm_empty : gen_typing.
#[export] Hint Extern 2 [ _ |- tZero ≅ tZero : _ ] =>
  simple eapply convtm_zero : gen_typing.
#[export] Hint Extern 2 [ _ |- tSucc _ ≅ tSucc _ : _ ] =>
  simple eapply convtm_succ : gen_typing.
#[export] Hint Extern 2 [ _ |- _ ≅ _ : tSig _ _ ] =>
  simple eapply convtm_eta_sig : gen_typing.
#[export] Hint Extern 2 [ _ |- tId _ _ _ ≅ tId _ _ _ : _ ] =>
  simple eapply convtm_Id : gen_typing.
#[export] Hint Extern 2 [ _ |- tRefl _ _ ≅ tRefl _ _ : _ ] =>
  simple eapply convtm_refl : gen_typing.
(* Priority 4 *)
#[export] Hint Resolve wft_term convty_term convtm_convneu | 4 : gen_typing.
(* Priority 6 *)
#[export] Hint Resolve ty_conv ty_exp convty_exp convtm_exp convtm_conv convneu_conv redtm_conv | 6 : gen_typing.
