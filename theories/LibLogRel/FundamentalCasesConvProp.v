(** The cases of the fundamental lemma for conversion of types and of
    terms but those of Σ, identity types and codes, for the Prop-valued
    logical relations of D3 and D5, generic over the terms and over the
    relation: the congruences of Π, Σ and identity types, β and η for
    functions, the eliminators of the natural numbers and of the empty
    type, and the equivalence rules. Each closes its premises, valid at
    levels of their own, at the sum of those levels. The validity of
    each rule and the cumulativity of validity are hypotheses, which
    each system proves of its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundTyEqPiCong to
    FundTmEqEmptyElimCong, FundTmEqRefl to FundTmEqTrans). Moved here
    from D3's Fundamental/CasesConv.v and its copy in MLTTTarget, with
    the terms and the relation made parameters; the cases for decoding
    are in FundamentalCasesConvElProp.v.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations ValidityProp
  FundamentalDefProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section FundamentalCasesConvProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term} `{Sig : HasSig term} `{Id : HasId term}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The type of the successor case of ℕ's eliminator, and the
      η-expansion of a function, as each system defines them. *)
  Variable elimSuccHypTy : term -> term.
  Variable eta_expand : term -> term.

  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation FundTy := (FundTyProp RedTyEq RedTmEq).
  Local Notation FundTyEq := (FundTyEqProp RedTyEq RedTmEq).
  Local Notation FundTm := (FundTmProp RedTyEq RedTmEq).
  Local Notation FundTmEq := (FundTmEqProp RedTyEq RedTmEq).
  Local Notation tProd := (Prod : term -> term -> term).
  Local Notation tLambda := (Lam : term -> term -> term).
  Local Notation tApp := (App : term -> term -> term).
  Local Notation tNat := (Nat : term).
  Local Notation tZero := (Zero : term).
  Local Notation tSucc := (Succ : term -> term).
  Local Notation tNatElim := (NatElim : term -> term -> term -> term -> term).
  Local Notation tEmpty := (Empty : term).
  Local Notation tEmptyElim := (EmptyElim : term -> term -> term).
  Local Notation tSig := (Sig : term -> term -> term).
  Local Notation tId := (Id : term -> term -> term -> term).

  (** Validity holds at every higher level. *)
  Hypothesis ty_cumu : forall {l l' Γ A B}, l <= l' -> VTyEq l Γ A B -> VTyEq l' Γ A B.
  Hypothesis tm_cumu : forall {l l' Γ t u A},
    l <= l' -> VTmEq l Γ t u A -> VTmEq l' Γ t u A.

  (** The equivalence rules of validity. *)
  Hypothesis ty_sym : forall {l Γ A B}, VTyEq l Γ A B -> VTyEq l Γ B A.
  Hypothesis ty_trans : forall {l l' Γ A B C},
    VTyEq l Γ A B -> VTyEq l' Γ B C -> VTyEq l Γ A C.
  Hypothesis tm_sym : forall {l Γ t u A}, VTmEq l Γ t u A -> VTmEq l Γ u t A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    VTmEq l Γ t u A -> VTmEq l Γ u v A -> VTmEq l Γ t v A.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    VTyEq l Γ A B -> VTmEq l' Γ t u B -> VTmEq l Γ t u A.

  (** The validity of the type formers. *)
  Hypothesis prod_valid : forall {l Γ F F' G G'},
    VTyEq l Γ F F' -> VTyEq l (Γ ,, F) G G' -> VTyEq l Γ (tProd F G) (tProd F' G').
  Hypothesis sig_valid : forall {l Γ F F' G G'},
    VTyEq l Γ F F' -> VTyEq l (Γ ,, F) G G' -> VTyEq l Γ (tSig F G) (tSig F' G').
  Hypothesis id_valid : forall {l Γ A A' x x' y y'},
    VTyEq l Γ A A' -> VTmEq l Γ x x' A -> VTmEq l Γ y y' A ->
    VTyEq l Γ (tId A x y) (tId A' x' y').
  (** The validity of the rules for functions, ℕ and the empty type. *)
  Hypothesis beta_valid : forall {l Γ F G t a},
    VTmEq l (Γ ,, F) t t G -> VTmEq l Γ a a F ->
    VTmEq l Γ (tApp (tLambda F t) a) t[a..] G[a..].
  Hypothesis app_valid : forall {l Γ F G t t' u u'},
    VTmEq l Γ t t' (tProd F G) -> VTmEq l Γ u u' F ->
    VTmEq l Γ (tApp t u) (tApp t' u') G[u..].
  Hypothesis lam_valid : forall {l Γ F F' F'' G t u},
    VTyEq l Γ F F' -> VTyEq l Γ F F'' -> VTmEq l (Γ ,, F) t u G ->
    VTmEq l Γ (tLambda F' t) (tLambda F'' u) (tProd F G).
  Hypothesis eta_valid : forall {l Γ F G f},
    VTmEq l Γ f f (tProd F G) ->
    VTmEq l Γ (tLambda F (eta_expand f)) f (tProd F G).
  Hypothesis succ_valid : forall {l Γ n n'},
    VTmEq l Γ n n' tNat -> VTmEq l Γ (tSucc n) (tSucc n') tNat.
  Hypothesis natElim_valid : forall {l Γ P Q hz hz' hs hs' n n'},
    VTyEq l (Γ ,, tNat) P Q -> VTmEq l Γ hz hz' P[tZero..] ->
    VTmEq l Γ hs hs' (elimSuccHypTy P) -> VTmEq l Γ n n' tNat ->
    VTmEq l Γ (tNatElim P hz hs n) (tNatElim Q hz' hs' n') P[n..].
  Hypothesis natElim_zero_valid : forall {l Γ P hz hs},
    VTyEq l (Γ ,, tNat) P P -> VTmEq l Γ hz hz P[tZero..] ->
    VTmEq l Γ hs hs (elimSuccHypTy P) ->
    VTmEq l Γ (tNatElim P hz hs tZero) hz P[tZero..].
  Hypothesis natElim_succ_valid : forall {l Γ P hz hs n},
    VTyEq l (Γ ,, tNat) P P -> VTmEq l Γ hz hz P[tZero..] ->
    VTmEq l Γ hs hs (elimSuccHypTy P) -> VTmEq l Γ n n tNat ->
    VTmEq l Γ (tNatElim P hz hs (tSucc n))
      (tApp (tApp hs n) (tNatElim P hz hs n)) P[(tSucc n)..].
  Hypothesis emptyElim_valid : forall {l Γ P Q e e'},
    VTyEq l (Γ ,, tEmpty) P Q -> VTmEq l Γ e e' tEmpty ->
    VTmEq l Γ (tEmptyElim P e) (tEmptyElim Q e') P[e..].

  (** Close a valid judgment at a level by one at a level below it. *)
  Local Ltac fund_up :=
    first
    [ eapply ty_cumu; [|eassumption]; lia
    | eapply tm_cumu; [|eassumption]; lia ].

  (** ** Conversion of types *)

  Lemma FundTyEqPiCong_prop {Γ A B C D} :
    FundTy Γ A -> FundTyEq Γ A B -> FundTyEq (Γ ,, A) C D ->
    FundTyEq Γ (tProd A C) (tProd B D).
  Proof.
    intros _ [l1 hAB] [l2 hCD]; exists (l1 + l2); apply prod_valid; fund_up.
  Qed.

  Lemma FundTyEqSigCong_prop {Γ A B C D} :
    FundTy Γ A -> FundTyEq Γ A B -> FundTyEq (Γ ,, A) C D ->
    FundTyEq Γ (tSig A C) (tSig B D).
  Proof.
    intros _ [l1 hAB] [l2 hCD]; exists (l1 + l2); apply sig_valid; fund_up.
  Qed.

  Lemma FundTyEqIdCong_prop {Γ A A' x x' y y'} :
    FundTyEq Γ A A' -> FundTmEq Γ A x x' -> FundTmEq Γ A y y' ->
    FundTyEq Γ (tId A x y) (tId A' x' y').
  Proof.
    intros [l1 hA] [l2 hx] [l3 hy]; exists (l1 + l2 + l3).
    apply id_valid; fund_up.
  Qed.

  Lemma FundTyEqRefl_prop {Γ A} : FundTy Γ A -> FundTyEq Γ A A.
  Proof. now intros. Qed.

  Lemma FundTyEqSym_prop {Γ A B} : FundTyEq Γ A B -> FundTyEq Γ B A.
  Proof. intros [l h]; exists l; exact (ty_sym h). Qed.

  Lemma FundTyEqTrans_prop {Γ A B C} :
    FundTyEq Γ A B -> FundTyEq Γ B C -> FundTyEq Γ A C.
  Proof. intros [l1 h1] [l2 h2]; exists l1; exact (ty_trans h1 h2). Qed.

  (** ** Conversion of terms: functions and natural numbers *)

  Lemma FundTmEqBRed_prop {Γ a t A B} :
    FundTy Γ A -> FundTm (Γ ,, A) B t -> FundTm Γ A a ->
    FundTmEq Γ B[a..] (tApp (tLambda A t) a) t[a..].
  Proof.
    intros _ [l1 ht] [l2 ha]; exists (l1 + l2); apply beta_valid; fund_up.
  Qed.

  Lemma FundTmEqAppCong_prop {Γ a b f g A B} :
    FundTmEq Γ (tProd A B) f g -> FundTmEq Γ A a b ->
    FundTmEq Γ B[a..] (tApp f a) (tApp g b).
  Proof.
    intros [l1 hf] [l2 ha]; exists (l1 + l2); eapply app_valid; fund_up.
  Qed.

  Lemma FundTmEqLambdaCong_prop {Γ t u A A' A'' B} :
    FundTy Γ A -> FundTyEq Γ A A' -> FundTyEq Γ A A'' ->
    FundTmEq (Γ ,, A) B t u ->
    FundTmEq Γ (tProd A B) (tLambda A' t) (tLambda A'' u).
  Proof.
    intros _ [l1 hA'] [l2 hA''] [l3 htu]; exists (l1 + l2 + l3).
    apply lam_valid; fund_up.
  Qed.

  Lemma FundTmEqFunEta_prop {Γ f A B} :
    FundTm Γ (tProd A B) f -> FundTmEq Γ (tProd A B) (tLambda A (eta_expand f)) f.
  Proof. intros [l hf]; exists l; exact (eta_valid hf). Qed.

  Lemma FundTmEqSuccCong_prop {Γ n n'} :
    FundTmEq Γ tNat n n' -> FundTmEq Γ tNat (tSucc n) (tSucc n').
  Proof. intros [l hn]; exists l; exact (succ_valid hn). Qed.

  Lemma FundTmEqNatElimCong_prop {Γ P P' hz hz' hs hs' n n'} :
    FundTyEq (Γ ,, tNat) P P' -> FundTmEq Γ P[tZero..] hz hz' ->
    FundTmEq Γ (elimSuccHypTy P) hs hs' -> FundTmEq Γ tNat n n' ->
    FundTmEq Γ P[n..] (tNatElim P hz hs n) (tNatElim P' hz' hs' n').
  Proof.
    intros [l1 hP] [l2 hz''] [l3 hs''] [l4 hn]; exists (l1 + l2 + l3 + l4).
    apply natElim_valid; fund_up.
  Qed.

  Lemma FundTmEqNatElimZero_prop {Γ P hz hs} :
    FundTy (Γ ,, tNat) P -> FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs ->
    FundTmEq Γ P[tZero..] (tNatElim P hz hs tZero) hz.
  Proof.
    intros [l1 hP] [l2 hz'] [l3 hs']; exists (l1 + l2 + l3).
    apply natElim_zero_valid; fund_up.
  Qed.

  Lemma FundTmEqNatElimSucc_prop {Γ P hz hs n} :
    FundTy (Γ ,, tNat) P -> FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs -> FundTm Γ tNat n ->
    FundTmEq Γ P[(tSucc n)..] (tNatElim P hz hs (tSucc n))
      (tApp (tApp hs n) (tNatElim P hz hs n)).
  Proof.
    intros [l1 hP] [l2 hz'] [l3 hs'] [l4 hn]; exists (l1 + l2 + l3 + l4).
    apply natElim_succ_valid; fund_up.
  Qed.

  Lemma FundTmEqEmptyElimCong_prop {Γ P P' e e'} :
    FundTyEq (Γ ,, tEmpty) P P' -> FundTmEq Γ tEmpty e e' ->
    FundTmEq Γ P[e..] (tEmptyElim P e) (tEmptyElim P' e').
  Proof.
    intros [l1 hP] [l2 he]; exists (l1 + l2); apply emptyElim_valid; fund_up.
  Qed.

  (** ** Conversion of terms: the equivalence rules *)

  Lemma FundTmEqRefl_prop {Γ t A} : FundTm Γ A t -> FundTmEq Γ A t t.
  Proof. now intros. Qed.

  Lemma FundTmEqConv_prop {Γ t t' A B} :
    FundTmEq Γ A t t' -> FundTyEq Γ A B -> FundTmEq Γ B t t'.
  Proof.
    intros [l1 ht] [l2 hAB]; exists l2.
    exact (tm_conv (ty_sym hAB) ht).
  Qed.

  Lemma FundTmEqSym_prop {Γ t t' A} : FundTmEq Γ A t t' -> FundTmEq Γ A t' t.
  Proof. intros [l h]; exists l; exact (tm_sym h). Qed.

  Lemma FundTmEqTrans_prop {Γ t t' t'' A} :
    FundTmEq Γ A t t' -> FundTmEq Γ A t' t'' -> FundTmEq Γ A t t''.
  Proof.
    intros [l1 h1] [l2 h2]; exists (l1 + l2).
    apply (tm_trans (u := t')); fund_up.
  Qed.
End FundamentalCasesConvProp.
