(** The cases of the fundamental lemma for conversion of codes, for the
    Prop-valued logical relations of D3 and D5, generic over the terms and
    over the relation: the congruences of the codes of Π, Σ and identity
    types and of lifts, and the computation of the lift of each code of D3's
    universes. The validity of each rule and the lowering of the terms of a
    decoding to the level of its code are hypotheses, which each system
    proves of its own relation; the cumulativity of validity is
    ValidityStructuralProp.v's, from the relation's class RedRelPER.

    Source: Written here, following the shape of LogRel-Coq's cases
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la
    Coq, CPP 2024, file theories/Fundamental.v at commit 9ca549d,
    FundTmEqPiCong for its Russell universe); the cases for codes are
    new with D3's universes. Moved here from D3's
    Fundamental/CasesConvCodes.v and its copy in MLTTTarget, with the
    terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  ValidityProp FundamentalDefProp LogRelPropLaws ValidityStructuralProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section FundamentalCasesConvCodesProp.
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
  Local Notation FundTmEq := (FundTmEqProp RedTyEq RedTmEq).
  Local Notation U := (Sort : nat -> term).
  Local Notation tEl := (El : term -> term).
  Local Notation cLift := (Lift : term -> term).

  (** Validity of terms holds at every higher level, and terms of the
      decoding of a code of [U j] are valid at level [j]. *)
  Local Notation tm_cumu := (VTmEq_cumu_prop RedTyEq RedTmEq).
  Hypothesis el_level : forall {l l' Γ j a a' x x'},
    VTmEq l Γ a a' (U j) -> VTmEq l' Γ x x' (tEl a) -> VTmEq j Γ x x' (tEl a).

  (** The validity of the codes' congruences. *)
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

  (** The validity of the lift's computation rules at each code. *)
  Hypothesis lift_cU_valid : forall {l Γ j k},
    VCtxOk Γ -> k < j -> S j < l ->
    VTmEq l Γ (cLift (code_U j k)) (code_U (S j) k) (U (S j)).
  Hypothesis lift_cNat_valid : forall {l Γ j},
    VCtxOk Γ -> S j < l ->
    VTmEq l Γ (cLift (code_Nat j)) (code_Nat (S j)) (U (S j)).
  Hypothesis lift_cEmpty_valid : forall {l Γ j},
    VCtxOk Γ -> S j < l ->
    VTmEq l Γ (cLift (code_Empty j)) (code_Empty (S j)) (U (S j)).
  Hypothesis lift_cProd_valid : forall {l Γ j a b},
    VTmEq l Γ a a (U j) -> VTmEq l (Γ ,, tEl a) b b (U j) -> S j < l ->
    VTmEq l Γ (cLift (code_Prod a b)) (code_Prod (cLift a) (cLift b)) (U (S j)).
  Hypothesis lift_cSig_valid : forall {l Γ j a b},
    VTmEq l Γ a a (U j) -> VTmEq l (Γ ,, tEl a) b b (U j) -> S j < l ->
    VTmEq l Γ (cLift (code_Sig a b)) (code_Sig (cLift a) (cLift b)) (U (S j)).
  Hypothesis lift_cId_valid : forall {l Γ j a x y},
    VTmEq l Γ a a (U j) -> VTmEq j Γ x x (tEl a) -> VTmEq j Γ y y (tEl a) ->
    S j < l -> VTmEq l Γ (cLift (code_Id a x y)) (code_Id (cLift a) x y) (U (S j)).

  (** Close a valid judgment at a level by one at a level below it. *)
  Local Ltac fund_up := eapply tm_cumu; [|eassumption]; lia.

  (** ** Congruences *)

  Lemma FundTmEqcProdCong_prop {Γ l a a' b b'} :
    FundTm Γ (U l) a -> FundTmEq Γ (U l) a a' ->
    FundTmEq (Γ ,, tEl a) (U l) b b' ->
    FundTmEq Γ (U l) (code_Prod a b) (code_Prod a' b').
  Proof.
    intros _ [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply cProd_valid; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcSigCong_prop {Γ l a a' b b'} :
    FundTm Γ (U l) a -> FundTmEq Γ (U l) a a' ->
    FundTmEq (Γ ,, tEl a) (U l) b b' ->
    FundTmEq Γ (U l) (code_Sig a b) (code_Sig a' b').
  Proof.
    intros _ [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply cSig_valid; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcIdCong_prop {Γ l a a' x x' y y'} :
    FundTmEq Γ (U l) a a' -> FundTmEq Γ (tEl a) x x' ->
    FundTmEq Γ (tEl a) y y' ->
    FundTmEq Γ (U l) (code_Id a x y) (code_Id a' x' y').
  Proof.
    intros [l1 ha] [l2 hx] [l3 hy]; exists (S l + l1).
    apply cId_valid; [fund_up|exact (el_level ha hx)
      |exact (el_level ha hy)|lia].
  Qed.

  Lemma FundTmEqcLiftCong_prop {Γ l a a'} :
    FundTmEq Γ (U l) a a' -> FundTmEq Γ (U (S l)) (cLift a) (cLift a').
  Proof.
    intros [l1 ha]; exists (S (S l)); eapply lift_valid; [lia|exact ha].
  Qed.

  (** ** Lifts of codes *)

  Lemma FundTmEqcLiftU_prop {Γ l j} :
    FundCon Γ -> j < l ->
    FundTmEq Γ (U (S l)) (cLift (code_U l j)) (code_U (S l) j).
  Proof.
    intros hΓ hj; exists (S (S l)); apply lift_cU_valid; [exact hΓ|lia|lia].
  Qed.

  Lemma FundTmEqcLiftNat_prop {Γ l} :
    FundCon Γ -> FundTmEq Γ (U (S l)) (cLift (code_Nat l)) (code_Nat (S l)).
  Proof.
    intros hΓ; exists (S (S l)); apply lift_cNat_valid; [exact hΓ|lia].
  Qed.

  Lemma FundTmEqcLiftEmpty_prop {Γ l} :
    FundCon Γ ->
    FundTmEq Γ (U (S l)) (cLift (code_Empty l)) (code_Empty (S l)).
  Proof.
    intros hΓ; exists (S (S l)); apply lift_cEmpty_valid; [exact hΓ|lia].
  Qed.

  Lemma FundTmEqcLiftProd_prop {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTmEq Γ (U (S l)) (cLift (code_Prod a b))
      (code_Prod (cLift a) (cLift b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S (S l) + l1 + l2).
    apply lift_cProd_valid; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcLiftSig_prop {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTmEq Γ (U (S l)) (cLift (code_Sig a b))
      (code_Sig (cLift a) (cLift b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S (S l) + l1 + l2).
    apply lift_cSig_valid; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcLiftId_prop {Γ l a x y} :
    FundTm Γ (U l) a -> FundTm Γ (tEl a) x -> FundTm Γ (tEl a) y ->
    FundTmEq Γ (U (S l)) (cLift (code_Id a x y)) (code_Id (cLift a) x y).
  Proof.
    intros [l1 ha] [l2 hx] [l3 hy]; exists (S (S l) + l1).
    apply lift_cId_valid; [fund_up|exact (el_level ha hx)
      |exact (el_level ha hy)|lia].
  Qed.
End FundamentalCasesConvCodesProp.
