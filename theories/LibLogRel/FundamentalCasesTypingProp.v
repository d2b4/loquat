(** The cases of the fundamental lemma for well-formed contexts, types and
    typed terms, for the Prop-valued logical relations of D3 and D5, generic
    over the terms and over the relation: contexts, the universes, Π types,
    ℕ, the empty type and decoding, the terms of functions, ℕ and the empty
    type, and conversion. Each rule's conclusion is valid when its premises
    are, at a level above theirs. The validity of each rule is a hypothesis,
    which each system proves of its own relation; the cumulativity of
    validity, the symmetry of valid types, the conversion of valid terms and
    the extension of a valid context are ValidityStructuralProp.v's, from
    the relation's class RedRelPER.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundConNil to FundTmConv);
    the case for decoding is new with D3's universes. Moved here from
    D3's Fundamental/CasesTyping.v and its copy in MLTTTarget, with the
    terms and the relation made parameters; the cases for Σ and identity
    types are in FundamentalCasesTypingSigIdProp, those for codes in
    FundamentalCasesTypingCodesProp.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  ValidityProp FundamentalDefProp LogRelPropLaws ValidityStructuralProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section FundamentalCasesTypingProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Sort : HasSort term} `{El : HasEl term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Context {RP : RedRelPER RedTyEq RedTmEq}.

  (** The type of the successor case of ℕ's eliminator, as each system
      defines it. *)
  Variable elimSuccHypTy : term -> term.

  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation FundCon := (FundConProp RedTyEq RedTmEq).
  Local Notation FundTy := (FundTyProp RedTyEq RedTmEq).
  Local Notation FundTyEq := (FundTyEqProp RedTyEq RedTmEq).
  Local Notation FundTm := (FundTmProp RedTyEq RedTmEq).
  Local Notation U := (Sort : nat -> term).
  Local Notation tEl := (El : term -> term).
  Local Notation tProd := (Prod : term -> term -> term).
  Local Notation tLambda := (Lam : term -> term -> term).
  Local Notation tApp := (App : term -> term -> term).
  Local Notation tNat := (Nat : term).
  Local Notation tZero := (Zero : term).
  Local Notation tSucc := (Succ : term -> term).
  Local Notation tNatElim := (NatElim : term -> term -> term -> term -> term).
  Local Notation tEmpty := (Empty : term).
  Local Notation tEmptyElim := (EmptyElim : term -> term -> term).

  (** Validity holds at every higher level (ValidityStructuralProp.v). *)
  Local Notation ty_cumu := (VTyEq_cumu_prop RedTyEq RedTmEq).
  Local Notation tm_cumu := (VTmEq_cumu_prop RedTyEq RedTmEq).

  (** Symmetry of valid types and conversion of valid terms
      (ValidityStructuralProp.v). *)
  Local Notation ty_sym := (VTyEq_sym_prop RedTyEq RedTmEq).
  Local Notation tm_conv := (VTmEq_conv_prop RedTyEq RedTmEq).

  (** Context extension (ValidityStructuralProp.v), and the validity of
      the variables. *)
  Local Notation ctx_snoc := (VCtx_snoc_prop RedTyEq RedTmEq).
  Hypothesis var_valid : forall {Γ n A},
    VCtxOk Γ -> in_ctx Γ n A -> exists l, VTmEq l Γ (Rel n) (Rel n) A.

  (** The validity of the universes, Π types, ℕ, the empty type and
      decoding. *)
  Hypothesis U_valid : forall {l Γ j}, VCtxOk Γ -> j < l -> VTyEq l Γ (U j) (U j).
  Hypothesis prod_valid : forall {l Γ F F' G G'},
    VTyEq l Γ F F' -> VTyEq l (Γ ,, F) G G' -> VTyEq l Γ (tProd F G) (tProd F' G').
  Hypothesis nat_valid : forall {l Γ}, VCtxOk Γ -> VTyEq l Γ tNat tNat.
  Hypothesis empty_valid : forall {l Γ}, VCtxOk Γ -> VTyEq l Γ tEmpty tEmpty.
  Hypothesis el_valid : forall {l Γ j a a'},
    VTmEq l Γ a a' (U j) -> VTyEq j Γ (tEl a) (tEl a').

  (** The validity of the rules for functions, ℕ and the empty type. *)
  Hypothesis lam_valid : forall {l Γ F F' F'' G t u},
    VTyEq l Γ F F' -> VTyEq l Γ F F'' -> VTmEq l (Γ ,, F) t u G ->
    VTmEq l Γ (tLambda F' t) (tLambda F'' u) (tProd F G).
  Hypothesis app_valid : forall {l Γ F G t t' u u'},
    VTmEq l Γ t t' (tProd F G) -> VTmEq l Γ u u' F ->
    VTmEq l Γ (tApp t u) (tApp t' u') G[u..].
  Hypothesis zero_valid : forall {l Γ}, VCtxOk Γ -> VTmEq l Γ tZero tZero tNat.
  Hypothesis succ_valid : forall {l Γ n n'},
    VTmEq l Γ n n' tNat -> VTmEq l Γ (tSucc n) (tSucc n') tNat.
  Hypothesis natElim_valid : forall {l Γ P Q hz hz' hs hs' n n'},
    VTyEq l (Γ ,, tNat) P Q -> VTmEq l Γ hz hz' P[tZero..] ->
    VTmEq l Γ hs hs' (elimSuccHypTy P) -> VTmEq l Γ n n' tNat ->
    VTmEq l Γ (tNatElim P hz hs n) (tNatElim Q hz' hs' n') P[n..].
  Hypothesis emptyElim_valid : forall {l Γ P Q e e'},
    VTyEq l (Γ ,, tEmpty) P Q -> VTmEq l Γ e e' tEmpty ->
    VTmEq l Γ (tEmptyElim P e) (tEmptyElim Q e') P[e..].

  (** Close a valid judgment at a level by one at a level below it. *)
  Local Ltac fund_up :=
    first
    [ eapply ty_cumu; [|eassumption]; lia
    | eapply tm_cumu; [|eassumption]; lia ].

  (** ** Contexts *)

  Lemma FundConNil_prop : FundCon nil.
  Proof. exact (valid_empty_prop RedTyEq RedTmEq). Qed.

  Lemma FundConCons_prop {Γ A} : FundCon Γ -> FundTy Γ A -> FundCon (Γ ,, A).
  Proof. intros _ [l hA]; exact (ctx_snoc hA). Qed.

  (** ** Types *)

  Lemma FundTyU_prop {Γ l} : FundCon Γ -> FundTy Γ (U l).
  Proof. intros hΓ; exists (S l); apply U_valid; [exact hΓ|lia]. Qed.

  Lemma FundTyPi_prop {Γ A B} :
    FundTy Γ A -> FundTy (Γ ,, A) B -> FundTy Γ (tProd A B).
  Proof.
    intros [l1 hA] [l2 hB]; exists (l1 + l2); apply prod_valid; fund_up.
  Qed.

  Lemma FundTyNat_prop {Γ} : FundCon Γ -> FundTy Γ tNat.
  Proof. intros hΓ; exists 0; exact (nat_valid hΓ). Qed.

  Lemma FundTyEmpty_prop {Γ} : FundCon Γ -> FundTy Γ tEmpty.
  Proof. intros hΓ; exists 0; exact (empty_valid hΓ). Qed.

  Lemma FundTyEl_prop {Γ l a} : FundTm Γ (U l) a -> FundTy Γ (tEl a).
  Proof. intros [l' ha]; exists l; exact (el_valid ha). Qed.

  (** ** Terms *)

  Lemma FundTmVar_prop {Γ n A} :
    FundCon Γ -> in_ctx Γ n A -> FundTm Γ A (Rel n).
  Proof. exact var_valid. Qed.

  Lemma FundTmLambda_prop {Γ A B t} :
    FundTy Γ A -> FundTm (Γ ,, A) B t -> FundTm Γ (tProd A B) (tLambda A t).
  Proof.
    intros [l1 hA] [l2 ht]; exists (l1 + l2); apply lam_valid; fund_up.
  Qed.

  Lemma FundTmApp_prop {Γ f a A B} :
    FundTm Γ (tProd A B) f -> FundTm Γ A a -> FundTm Γ B[a..] (tApp f a).
  Proof.
    intros [l1 hf] [l2 ha]; exists (l1 + l2); eapply app_valid; fund_up.
  Qed.

  Lemma FundTmZero_prop {Γ} : FundCon Γ -> FundTm Γ tNat tZero.
  Proof. intros hΓ; exists 0; exact (zero_valid hΓ). Qed.

  Lemma FundTmSucc_prop {Γ n} : FundTm Γ tNat n -> FundTm Γ tNat (tSucc n).
  Proof. intros [l hn]; exists l; exact (succ_valid hn). Qed.

  Lemma FundTmNatElim_prop {Γ P hz hs n} :
    FundTy (Γ ,, tNat) P -> FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs -> FundTm Γ tNat n ->
    FundTm Γ P[n..] (tNatElim P hz hs n).
  Proof.
    intros [l1 hP] [l2 hz'] [l3 hs'] [l4 hn]; exists (l1 + l2 + l3 + l4).
    apply natElim_valid; fund_up.
  Qed.

  Lemma FundTmEmptyElim_prop {Γ P e} :
    FundTy (Γ ,, tEmpty) P -> FundTm Γ tEmpty e ->
    FundTm Γ P[e..] (tEmptyElim P e).
  Proof.
    intros [l1 hP] [l2 he]; exists (l1 + l2); apply emptyElim_valid; fund_up.
  Qed.

  (** ** Conversion *)

  Lemma FundTmConv_prop {Γ t A B} :
    FundTm Γ A t -> FundTyEq Γ A B -> FundTm Γ B t.
  Proof.
    intros [l1 ht] [l2 hAB]; exists l2.
    exact (tm_conv (ty_sym hAB) ht).
  Qed.
End FundamentalCasesTypingProp.
