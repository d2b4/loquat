(** The cases of the fundamental lemma for decoding, for the Prop-valued
    logical relations of D3 and D5, generic over the terms and over the
    relation: decoding's congruence and its computation rules at each code.
    Each concludes at the level of the universe its code lives in, or at
    level 0 for the codes of ℕ and of the empty type. The validity of
    decoding and of its rules are hypotheses, which each system proves of
    its own relation; the cumulativity of validity is
    ValidityStructuralProp.v's, from the relation's class RedRelPER.

    Source: Written here, following the shape of LogRel-Coq's cases
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la
    Coq, CPP 2024, file theories/Fundamental.v at commit 9ca549d); the
    cases for decoding are new with D3's universes. Moved here from
    D3's Fundamental/CasesConv.v and its copy in MLTTTarget, with the
    terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  ValidityProp FundamentalDefProp LogRelPropLaws ValidityStructuralProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section FundamentalCasesConvElProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
    `{Prod : HasProd term} `{Nat : HasNat term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Id : HasId term}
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
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation FundCon := (FundConProp RedTyEq RedTmEq).
  Local Notation FundTyEq := (FundTyEqProp RedTyEq RedTmEq).
  Local Notation FundTm := (FundTmProp RedTyEq RedTmEq).
  Local Notation FundTmEq := (FundTmEqProp RedTyEq RedTmEq).
  Local Notation U := (Sort : nat -> term).
  Local Notation tEl := (El : term -> term).
  Local Notation cLift := (Lift : term -> term).
  Local Notation tProd := (Prod : term -> term -> term).
  Local Notation tNat := (Nat : term).
  Local Notation tEmpty := (Empty : term).
  Local Notation tSig := (Sig : term -> term -> term).
  Local Notation tId := (Id : term -> term -> term -> term).

  (** Validity holds at every higher level (ValidityStructuralProp.v). *)
  Local Notation ty_cumu := (VTyEq_cumu_prop RedTyEq RedTmEq).
  Local Notation tm_cumu := (VTmEq_cumu_prop RedTyEq RedTmEq).

  (** The validity of decoding, and terms of the decoding of a code of
      [U j] valid at level [j]. *)
  Hypothesis el_valid : forall {l Γ j a a'},
    VTmEq l Γ a a' (U j) -> VTyEq j Γ (tEl a) (tEl a').
  Hypothesis el_level : forall {l l' Γ j a a' x x'},
    VTmEq l Γ a a' (U j) -> VTmEq l' Γ x x' (tEl a) -> VTmEq j Γ x x' (tEl a).

  (** The computation rules of decoding. *)
  Hypothesis el_cU_valid : forall {Γ j k},
    VCtxOk Γ -> k < j -> VTyEq j Γ (tEl (code_U j k)) (U k).
  Hypothesis el_cNat_valid : forall {l Γ j},
    VCtxOk Γ -> VTyEq l Γ (tEl (code_Nat j)) tNat.
  Hypothesis el_cEmpty_valid : forall {l Γ j},
    VCtxOk Γ -> VTyEq l Γ (tEl (code_Empty j)) tEmpty.
  Hypothesis el_cProd_valid : forall {l Γ j a b},
    VTmEq l Γ a a (U j) -> VTmEq l (Γ ,, tEl a) b b (U j) ->
    VTyEq j Γ (tEl (code_Prod a b)) (tProd (tEl a) (tEl b)).
  Hypothesis el_cSig_valid : forall {l Γ j a b},
    VTmEq l Γ a a (U j) -> VTmEq l (Γ ,, tEl a) b b (U j) ->
    VTyEq j Γ (tEl (code_Sig a b)) (tSig (tEl a) (tEl b)).
  Hypothesis el_cId_valid : forall {l Γ j a x y},
    VTmEq l Γ a a (U j) -> VTmEq j Γ x x (tEl a) -> VTmEq j Γ y y (tEl a) ->
    VTyEq j Γ (tEl (code_Id a x y)) (tId (tEl a) x y).
  Hypothesis el_lift_valid : forall {l Γ j a a'},
    VTmEq l Γ a a' (U j) -> VTyEq j Γ (tEl (cLift a)) (tEl a').

  (** Close a valid judgment at a level by one at a level below it. *)
  Local Ltac fund_up :=
    first
    [ eapply ty_cumu; [|eassumption]; lia
    | eapply tm_cumu; [|eassumption]; lia ].

  (** ** Decoding *)

  Lemma FundTyEqElCong_prop {Γ l a a'} :
    FundTmEq Γ (U l) a a' -> FundTyEq Γ (tEl a) (tEl a').
  Proof. intros [l' ha]; exists l; exact (el_valid ha). Qed.

  Lemma FundTyEqElU_prop {Γ l j} :
    FundCon Γ -> j < l -> FundTyEq Γ (tEl (code_U l j)) (U j).
  Proof. intros hΓ hj; exists l; exact (el_cU_valid hΓ hj). Qed.

  Lemma FundTyEqElNat_prop {Γ l} :
    FundCon Γ -> FundTyEq Γ (tEl (code_Nat l)) tNat.
  Proof. intros hΓ; exists 0; exact (el_cNat_valid hΓ). Qed.

  Lemma FundTyEqElEmpty_prop {Γ l} :
    FundCon Γ -> FundTyEq Γ (tEl (code_Empty l)) tEmpty.
  Proof. intros hΓ; exists 0; exact (el_cEmpty_valid hΓ). Qed.

  Lemma FundTyEqElProd_prop {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTyEq Γ (tEl (code_Prod a b)) (tProd (tEl a) (tEl b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists l.
    apply (el_cProd_valid (l := l1 + l2)); fund_up.
  Qed.

  Lemma FundTyEqElSig_prop {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTyEq Γ (tEl (code_Sig a b)) (tSig (tEl a) (tEl b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists l.
    apply (el_cSig_valid (l := l1 + l2)); fund_up.
  Qed.

  Lemma FundTyEqElId_prop {Γ l a x y} :
    FundTm Γ (U l) a -> FundTm Γ (tEl a) x -> FundTm Γ (tEl a) y ->
    FundTyEq Γ (tEl (code_Id a x y)) (tId (tEl a) x y).
  Proof.
    intros [l1 ha] [l2 hx] [l3 hy]; exists l.
    exact (el_cId_valid ha (el_level ha hx) (el_level ha hy)).
  Qed.

  Lemma FundTyEqElLift_prop {Γ l a} :
    FundTm Γ (U l) a -> FundTyEq Γ (tEl (cLift a)) (tEl a).
  Proof. intros [l1 ha]; exists l; exact (el_lift_valid ha). Qed.
End FundamentalCasesConvElProp.
