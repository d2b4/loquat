(** The cases of the fundamental lemma for the types and typed terms of Σ
    and identity types, for the Prop-valued logical relations of D3 and D5,
    generic over the terms and over the relation: the types, pairs,
    projections, reflexivity and J. Each closes its premises, valid at
    levels of their own, at the sum of those levels. The validity of each
    rule is a hypothesis, which each system proves of its own relation; the
    cumulativity of validity is ValidityStructuralProp.v's, from the
    relation's class RedRelPER.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundTySig, FundTyId and
    FundTmPair to FundTmIdElim). Moved here from D3's
    Fundamental/CasesTyping.v and its copy in MLTTTarget, with the terms
    and the relation made parameters, split from
    FundamentalCasesTypingProp by subject.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  ValidityProp FundamentalDefProp LogRelPropLaws ValidityStructuralProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws WellWeakening.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section FundamentalCasesTypingSigIdProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Sig : HasSig term} `{Pair : HasPair term}
    `{Fst : HasFst term} `{Snd : HasSnd term} `{Id : HasId term}
    `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Context {RP : RedRelPER RedTyEq RedTmEq}.

  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation FundTy := (FundTyProp RedTyEq RedTmEq).
  Local Notation FundTm := (FundTmProp RedTyEq RedTmEq).
  Local Notation tSig := (Sig : term -> term -> term).
  Local Notation tPair := (Pair : term -> term -> term -> term -> term).
  Local Notation tFst := (Fst : term -> term).
  Local Notation tSnd := (Snd : term -> term).
  Local Notation tId := (Id : term -> term -> term -> term).
  Local Notation tRefl := (Refl : term -> term -> term).
  Local Notation tIdElim := (IdElim : term -> term -> term -> term -> term -> term -> term).

  (** The last type of the context of J's motive. *)
  Local Notation idCtx Γ A x := (tId A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)).

  (** Validity holds at every higher level (ValidityStructuralProp.v). *)
  Local Notation ty_cumu := (VTyEq_cumu_prop RedTyEq RedTmEq).
  Local Notation tm_cumu := (VTmEq_cumu_prop RedTyEq RedTmEq).

  (** The validity of Σ and identity types and of their rules. *)
  Hypothesis sig_valid : forall {l Γ F F' G G'},
    VTyEq l Γ F F' -> VTyEq l (Γ ,, F) G G' -> VTyEq l Γ (tSig F G) (tSig F' G').
  Hypothesis id_valid : forall {l Γ A A' x x' y y'},
    VTyEq l Γ A A' -> VTmEq l Γ x x' A -> VTmEq l Γ y y' A ->
    VTyEq l Γ (tId A x y) (tId A' x' y').
  Hypothesis pair_valid : forall {l Γ A A' A'' B B' B'' a a' b b'},
    VTyEq l Γ A A' -> VTyEq l Γ A A'' -> VTyEq l (Γ ,, A) B B' ->
    VTyEq l (Γ ,, A) B B'' -> VTmEq l Γ a a' A -> VTmEq l Γ b b' B[a..] ->
    VTmEq l Γ (tPair A' B' a b) (tPair A'' B'' a' b') (tSig A B).
  Hypothesis fst_valid : forall {l Γ F G p p'},
    VTmEq l Γ p p' (tSig F G) -> VTmEq l Γ (tFst p) (tFst p') F.
  Hypothesis snd_valid : forall {l Γ F G p p'},
    VTmEq l Γ p p' (tSig F G) -> VTmEq l Γ (tSnd p) (tSnd p') G[(tFst p)..].
  Hypothesis refl_valid : forall {l Γ A A' x x'},
    VTyEq l Γ A A' -> VTmEq l Γ x x' A -> VTmEq l Γ (tRefl A x) (tRefl A' x') (tId A x x).
  Hypothesis idElim_valid : forall {l Γ A A' x x' P P' hr hr' y y' e e'},
    VTyEq l Γ A A' -> VTmEq l Γ x x' A -> VTyEq l (Γ ,, A ,, idCtx Γ A x) P P' ->
    VTmEq l Γ hr hr' P[tRefl A x .: x..] -> VTmEq l Γ y y' A ->
    VTmEq l Γ e e' (tId A x y) ->
    VTmEq l Γ (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..].

  (** Close a valid judgment at a level by one at a level below it. *)
  Local Ltac fund_up :=
    first
    [ eapply ty_cumu; [|eassumption]; lia
    | eapply tm_cumu; [|eassumption]; lia ].

  (** ** Types *)

  Lemma FundTySig_prop {Γ A B} :
    FundTy Γ A -> FundTy (Γ ,, A) B -> FundTy Γ (tSig A B).
  Proof.
    intros [l1 hA] [l2 hB]; exists (l1 + l2); apply sig_valid; fund_up.
  Qed.

  Lemma FundTyId_prop {Γ A x y} :
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ A y -> FundTy Γ (tId A x y).
  Proof.
    intros [l1 hA] [l2 hx] [l3 hy]; exists (l1 + l2 + l3).
    apply id_valid; fund_up.
  Qed.

  (** ** Terms *)

  Lemma FundTmPair_prop {Γ A B a b} :
    FundTy Γ A -> FundTy (Γ ,, A) B -> FundTm Γ A a -> FundTm Γ B[a..] b ->
    FundTm Γ (tSig A B) (tPair A B a b).
  Proof.
    intros [l1 hA] [l2 hB] [l3 ha] [l4 hb]; exists (l1 + l2 + l3 + l4).
    apply pair_valid; fund_up.
  Qed.

  Lemma FundTmFst_prop {Γ A B p} : FundTm Γ (tSig A B) p -> FundTm Γ A (tFst p).
  Proof. intros [l hp]; exists l; exact (fst_valid hp). Qed.

  Lemma FundTmSnd_prop {Γ A B p} :
    FundTm Γ (tSig A B) p -> FundTm Γ B[(tFst p)..] (tSnd p).
  Proof. intros [l hp]; exists l; exact (snd_valid hp). Qed.

  Lemma FundTmRefl_prop {Γ A x} :
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ (tId A x x) (tRefl A x).
  Proof.
    intros [l1 hA] [l2 hx]; exists (l1 + l2); apply refl_valid; fund_up.
  Qed.

  Lemma FundTmIdElim_prop {Γ A x P hr y e} :
    FundTy Γ A -> FundTm Γ A x -> FundTy (Γ ,, A ,, idCtx Γ A x) P ->
    FundTm Γ P[tRefl A x .: x..] hr -> FundTm Γ A y -> FundTm Γ (tId A x y) e ->
    FundTm Γ P[e .: y..] (tIdElim A x P hr y e).
  Proof.
    intros [l1 hA] [l2 hx] [l3 hP] [l4 hhr] [l5 hy] [l6 he].
    exists (l1 + l2 + l3 + l4 + l5 + l6); apply idElim_valid; fund_up.
  Qed.
End FundamentalCasesTypingSigIdProp.
