(** The cases of the fundamental lemma for the typing of codes, for the
    Prop-valued logical relations of D3 and D5, generic over the terms and
    over the relation: the codes of the universes, ℕ, the empty type, Π, Σ
    and identity types, and lifts. The validity of each code and the
    lowering of the terms of a decoding to the level of its code are
    hypotheses, which each system proves of its own relation; the
    cumulativity of validity is ValidityStructuralProp.v's, from the
    relation's class RedRelPER.

    Source: Written here, following the shape of LogRel-Coq's cases
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la
    Coq, CPP 2024, file theories/Fundamental.v at commit 9ca549d); the
    cases for codes are new with D3's universes. Moved here from D3's
    Fundamental/CasesTyping.v and its copy in MLTTTarget, with the
    terms and the relation made parameters, split from
    FundamentalCasesTypingProp by subject.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  ValidityProp FundamentalDefProp LogRelPropLaws ValidityStructuralProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section FundamentalCasesTypingCodesProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Context {RP : RedRelPER RedTyEq RedTmEq}.

  (** The codes: of the universe [k] in the universe [j], of ℕ and of
      the empty type in the universe [j], and of Π, Σ and identity
      types. *)
  Variable code_U : nat -> nat -> term.
  Variables code_Nat code_Empty : nat -> term.
  Variables code_Prod code_Sig : term -> term -> term.
  Variable code_Id : term -> term -> term -> term.

  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation FundCon := (FundConProp RedTyEq RedTmEq).
  Local Notation FundTm := (FundTmProp RedTyEq RedTmEq).
  Local Notation U := (Sort : nat -> term).
  Local Notation tEl := (El : term -> term).
  Local Notation cLift := (Lift : term -> term).

  (** Validity of terms holds at every higher level, and terms of the
      decoding of a code of [U j] are valid at level [j]. *)
  Local Notation tm_cumu := (VTmEq_cumu_prop RedTyEq RedTmEq).
  Hypothesis el_level : forall {l l' Γ j a a' x x'},
    VTmEq l Γ a a' (U j) -> VTmEq l' Γ x x' (tEl a) -> VTmEq j Γ x x' (tEl a).

  (** The validity of the codes. *)
  Hypothesis cU_valid : forall {l Γ j k},
    VCtxOk Γ -> k < j -> j < l -> VTmEq l Γ (code_U j k) (code_U j k) (U j).
  Hypothesis cNat_valid : forall {l Γ j},
    VCtxOk Γ -> j < l -> VTmEq l Γ (code_Nat j) (code_Nat j) (U j).
  Hypothesis cEmpty_valid : forall {l Γ j},
    VCtxOk Γ -> j < l -> VTmEq l Γ (code_Empty j) (code_Empty j) (U j).
  Hypothesis cProd_valid : forall {l Γ j a a' b b'},
    VTmEq l Γ a a' (U j) -> VTmEq l (Γ ,, tEl a) b b' (U j) -> j < l ->
    VTmEq l Γ (code_Prod a b) (code_Prod a' b') (U j).
  Hypothesis cSig_valid : forall {l Γ j a a' b b'},
    VTmEq l Γ a a' (U j) -> VTmEq l (Γ ,, tEl a) b b' (U j) -> j < l ->
    VTmEq l Γ (code_Sig a b) (code_Sig a' b') (U j).
  Hypothesis cId_valid : forall {l Γ j a a' x x' y y'},
    VTmEq l Γ a a' (U j) -> VTmEq j Γ x x' (tEl a) ->
    VTmEq j Γ y y' (tEl a) -> j < l ->
    VTmEq l Γ (code_Id a x y) (code_Id a' x' y') (U j).
  Hypothesis lift_valid : forall {l l' Γ j a a'},
    S j < l' -> VTmEq l Γ a a' (U j) ->
    VTmEq l' Γ (cLift a) (cLift a') (U (S j)).

  (** Close a valid judgment at a level by one at a level below it. *)
  Local Ltac fund_up := eapply tm_cumu; [|eassumption]; lia.

  Lemma FundTmcU_prop {Γ l j} : FundCon Γ -> j < l -> FundTm Γ (U l) (code_U l j).
  Proof. intros hΓ hj; exists (S l); apply cU_valid; [exact hΓ|lia|lia]. Qed.

  Lemma FundTmcNat_prop {Γ l} : FundCon Γ -> FundTm Γ (U l) (code_Nat l).
  Proof. intros hΓ; exists (S l); apply cNat_valid; [exact hΓ|lia]. Qed.

  Lemma FundTmcEmpty_prop {Γ l} : FundCon Γ -> FundTm Γ (U l) (code_Empty l).
  Proof. intros hΓ; exists (S l); apply cEmpty_valid; [exact hΓ|lia]. Qed.

  Lemma FundTmcProd_prop {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTm Γ (U l) (code_Prod a b).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply cProd_valid; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmcSig_prop {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTm Γ (U l) (code_Sig a b).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply cSig_valid; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmcId_prop {Γ l a x y} :
    FundTm Γ (U l) a -> FundTm Γ (tEl a) x -> FundTm Γ (tEl a) y ->
    FundTm Γ (U l) (code_Id a x y).
  Proof.
    intros [l1 ha] [l2 hx] [l3 hy]; exists (S l + l1).
    apply cId_valid; [fund_up|exact (el_level ha hx)
      |exact (el_level ha hy)|lia].
  Qed.

  Lemma FundTmcLift_prop {Γ l a} :
    FundTm Γ (U l) a -> FundTm Γ (U (S l)) (cLift a).
  Proof.
    intros [l1 ha]; exists (S (S l)); eapply lift_valid; [lia|exact ha].
  Qed.
End FundamentalCasesTypingCodesProp.
